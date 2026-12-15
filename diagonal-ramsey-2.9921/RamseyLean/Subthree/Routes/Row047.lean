import Subthree.CheckedTree
import Subthree.Sides.Part303
import Subthree.Sides.Part304
import Subthree.Sides.Part305
import Subthree.Sides.Part306
import Subthree.Sides.Part307
import Subthree.Sides.Part308

/-! All 2573 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R047
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : PairRow := ⟨.b3,11,7,0,85403964,60097701386406⟩
theorem member : row ∈ pairs := by decide +kernel
def gx : Grid := ⟨220,92,0,0⟩
def gy : Grid := ⟨140,92,0,0⟩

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

def t24055 : Card gx false := ⟨Group303.side24055,Group303.side24055_sound⟩
def t24056 : Card gy true := ⟨Group303.side24056,Group303.side24056_sound⟩
def t24057 : Card gy true := ⟨Group303.side24057,Group303.side24057_sound⟩
def t24058 : Card gx false := ⟨Group303.side24058,Group303.side24058_sound⟩
def t24059 : Card gx false := ⟨Group303.side24059,Group303.side24059_sound⟩
def t24060 : Card gy true := ⟨Group303.side24060,Group303.side24060_sound⟩
def t24061 : Card gy true := ⟨Group303.side24061,Group303.side24061_sound⟩
def t24062 : Card gx false := ⟨Group303.side24062,Group303.side24062_sound⟩
def t24063 : Card gy true := ⟨Group303.side24063,Group303.side24063_sound⟩
def t24064 : Card gx false := ⟨Group303.side24064,Group303.side24064_sound⟩
def t24065 : Card gy true := ⟨Group303.side24065,Group303.side24065_sound⟩
def t24066 : Card gy true := ⟨Group303.side24066,Group303.side24066_sound⟩
def t24067 : Card gy true := ⟨Group303.side24067,Group303.side24067_sound⟩
def t24068 : Card gx false := ⟨Group303.side24068,Group303.side24068_sound⟩
def t24069 : Card gx false := ⟨Group303.side24069,Group303.side24069_sound⟩
def t24070 : Card gy true := ⟨Group303.side24070,Group303.side24070_sound⟩
def t24071 : Card gy true := ⟨Group303.side24071,Group303.side24071_sound⟩
def t24072 : Card gx false := ⟨Group303.side24072,Group303.side24072_sound⟩
def t24073 : Card gx false := ⟨Group303.side24073,Group303.side24073_sound⟩
def t24074 : Card gx false := ⟨Group303.side24074,Group303.side24074_sound⟩
def t24075 : Card gx false := ⟨Group303.side24075,Group303.side24075_sound⟩
def t24076 : Card gx false := ⟨Group303.side24076,Group303.side24076_sound⟩
def t24077 : Card gx false := ⟨Group303.side24077,Group303.side24077_sound⟩
def t24078 : Card gx false := ⟨Group303.side24078,Group303.side24078_sound⟩
def t24079 : Card gx false := ⟨Group303.side24079,Group303.side24079_sound⟩
def t24080 : Card gx false := ⟨Group303.side24080,Group303.side24080_sound⟩
def t24081 : Card gy true := ⟨Group303.side24081,Group303.side24081_sound⟩
def t24082 : Card gy true := ⟨Group303.side24082,Group303.side24082_sound⟩
def t24083 : Card gy true := ⟨Group303.side24083,Group303.side24083_sound⟩
def t24084 : Card gy true := ⟨Group303.side24084,Group303.side24084_sound⟩
def t24085 : Card gy true := ⟨Group303.side24085,Group303.side24085_sound⟩
def t24086 : Card gy true := ⟨Group303.side24086,Group303.side24086_sound⟩
def t24087 : Card gx false := ⟨Group303.side24087,Group303.side24087_sound⟩
def t24088 : Card gx false := ⟨Group303.side24088,Group303.side24088_sound⟩
def t24089 : Card gx false := ⟨Group303.side24089,Group303.side24089_sound⟩
def t24090 : Card gx false := ⟨Group303.side24090,Group303.side24090_sound⟩
def t24091 : Card gy true := ⟨Group303.side24091,Group303.side24091_sound⟩
def t24092 : Card gy true := ⟨Group303.side24092,Group303.side24092_sound⟩
def t24093 : Card gx false := ⟨Group303.side24093,Group303.side24093_sound⟩
def t24094 : Card gx false := ⟨Group303.side24094,Group303.side24094_sound⟩
def t24095 : Card gx false := ⟨Group303.side24095,Group303.side24095_sound⟩
def t24096 : Card gx false := ⟨Group303.side24096,Group303.side24096_sound⟩
def t24097 : Card gy true := ⟨Group303.side24097,Group303.side24097_sound⟩
def t24098 : Card gy true := ⟨Group303.side24098,Group303.side24098_sound⟩
def t24099 : Card gy true := ⟨Group303.side24099,Group303.side24099_sound⟩
def t24100 : Card gy true := ⟨Group303.side24100,Group303.side24100_sound⟩
def t24101 : Card gy true := ⟨Group303.side24101,Group303.side24101_sound⟩
def t24102 : Card gy true := ⟨Group303.side24102,Group303.side24102_sound⟩
def t24103 : Card gy true := ⟨Group303.side24103,Group303.side24103_sound⟩
def t24104 : Card gy true := ⟨Group303.side24104,Group303.side24104_sound⟩
def t24105 : Card gy true := ⟨Group303.side24105,Group303.side24105_sound⟩
def t24106 : Card gx false := ⟨Group304.side24106,Group304.side24106_sound⟩
def t24107 : Card gx false := ⟨Group304.side24107,Group304.side24107_sound⟩
def t24108 : Card gx false := ⟨Group304.side24108,Group304.side24108_sound⟩
def t24109 : Card gy true := ⟨Group304.side24109,Group304.side24109_sound⟩
def t24110 : Card gy true := ⟨Group304.side24110,Group304.side24110_sound⟩
def t24111 : Card gy true := ⟨Group304.side24111,Group304.side24111_sound⟩
def t24112 : Card gy true := ⟨Group304.side24112,Group304.side24112_sound⟩
def t24113 : Card gx false := ⟨Group304.side24113,Group304.side24113_sound⟩
def t24114 : Card gx false := ⟨Group304.side24114,Group304.side24114_sound⟩
def t24115 : Card gx false := ⟨Group304.side24115,Group304.side24115_sound⟩
def t24116 : Card gx false := ⟨Group304.side24116,Group304.side24116_sound⟩
def t24117 : Card gx false := ⟨Group304.side24117,Group304.side24117_sound⟩
def t24118 : Card gx false := ⟨Group304.side24118,Group304.side24118_sound⟩
def t24119 : Card gx false := ⟨Group304.side24119,Group304.side24119_sound⟩
def t24120 : Card gx false := ⟨Group304.side24120,Group304.side24120_sound⟩
def t24121 : Card gx false := ⟨Group304.side24121,Group304.side24121_sound⟩
def t24122 : Card gx false := ⟨Group304.side24122,Group304.side24122_sound⟩
def t24123 : Card gx false := ⟨Group304.side24123,Group304.side24123_sound⟩
def t24124 : Card gx false := ⟨Group304.side24124,Group304.side24124_sound⟩
def t24125 : Card gx false := ⟨Group304.side24125,Group304.side24125_sound⟩
def t24126 : Card gy true := ⟨Group304.side24126,Group304.side24126_sound⟩
def t24127 : Card gx false := ⟨Group304.side24127,Group304.side24127_sound⟩
def t24128 : Card gx false := ⟨Group304.side24128,Group304.side24128_sound⟩
def t24129 : Card gx false := ⟨Group304.side24129,Group304.side24129_sound⟩
def t24130 : Card gx false := ⟨Group304.side24130,Group304.side24130_sound⟩
def t24131 : Card gx false := ⟨Group304.side24131,Group304.side24131_sound⟩
def t24132 : Card gx false := ⟨Group304.side24132,Group304.side24132_sound⟩
def t24133 : Card gx false := ⟨Group304.side24133,Group304.side24133_sound⟩
def t24134 : Card gx false := ⟨Group304.side24134,Group304.side24134_sound⟩
def t24135 : Card gx false := ⟨Group304.side24135,Group304.side24135_sound⟩
def t24136 : Card gx false := ⟨Group304.side24136,Group304.side24136_sound⟩
def t24137 : Card gx false := ⟨Group304.side24137,Group304.side24137_sound⟩
def t24138 : Card gx false := ⟨Group304.side24138,Group304.side24138_sound⟩
def t24139 : Card gx false := ⟨Group304.side24139,Group304.side24139_sound⟩
def t24140 : Card gx false := ⟨Group304.side24140,Group304.side24140_sound⟩
def t24141 : Card gx false := ⟨Group304.side24141,Group304.side24141_sound⟩
def t24142 : Card gx false := ⟨Group304.side24142,Group304.side24142_sound⟩
def t24143 : Card gx false := ⟨Group304.side24143,Group304.side24143_sound⟩
def t24144 : Card gx false := ⟨Group304.side24144,Group304.side24144_sound⟩
def t24145 : Card gx false := ⟨Group304.side24145,Group304.side24145_sound⟩
def t24146 : Card gx false := ⟨Group304.side24146,Group304.side24146_sound⟩
def t24147 : Card gx false := ⟨Group304.side24147,Group304.side24147_sound⟩
def t24148 : Card gx false := ⟨Group304.side24148,Group304.side24148_sound⟩
def t24149 : Card gx false := ⟨Group304.side24149,Group304.side24149_sound⟩
def t24150 : Card gx false := ⟨Group304.side24150,Group304.side24150_sound⟩
def t24151 : Card gx false := ⟨Group304.side24151,Group304.side24151_sound⟩
def t24152 : Card gx false := ⟨Group304.side24152,Group304.side24152_sound⟩
def t24153 : Card gx false := ⟨Group304.side24153,Group304.side24153_sound⟩
def t24154 : Card gx false := ⟨Group304.side24154,Group304.side24154_sound⟩
def t24155 : Card gx false := ⟨Group304.side24155,Group304.side24155_sound⟩
def t24156 : Card gx false := ⟨Group304.side24156,Group304.side24156_sound⟩
def t24157 : Card gx false := ⟨Group304.side24157,Group304.side24157_sound⟩
def t24158 : Card gx false := ⟨Group304.side24158,Group304.side24158_sound⟩
def t24159 : Card gy true := ⟨Group304.side24159,Group304.side24159_sound⟩
def t24160 : Card gy true := ⟨Group304.side24160,Group304.side24160_sound⟩
def t24161 : Card gx false := ⟨Group304.side24161,Group304.side24161_sound⟩
def t24162 : Card gx false := ⟨Group304.side24162,Group304.side24162_sound⟩
def t24163 : Card gx false := ⟨Group304.side24163,Group304.side24163_sound⟩
def t24164 : Card gx false := ⟨Group304.side24164,Group304.side24164_sound⟩
def t24165 : Card gx false := ⟨Group304.side24165,Group304.side24165_sound⟩
def t24166 : Card gx false := ⟨Group304.side24166,Group304.side24166_sound⟩
def t24167 : Card gx false := ⟨Group304.side24167,Group304.side24167_sound⟩
def t24168 : Card gx false := ⟨Group304.side24168,Group304.side24168_sound⟩
def t24169 : Card gx false := ⟨Group304.side24169,Group304.side24169_sound⟩
def t24170 : Card gx false := ⟨Group304.side24170,Group304.side24170_sound⟩
def t24171 : Card gx false := ⟨Group304.side24171,Group304.side24171_sound⟩
def t24172 : Card gx false := ⟨Group304.side24172,Group304.side24172_sound⟩
def t24173 : Card gx false := ⟨Group304.side24173,Group304.side24173_sound⟩
def t24174 : Card gx false := ⟨Group304.side24174,Group304.side24174_sound⟩
def t24175 : Card gx false := ⟨Group304.side24175,Group304.side24175_sound⟩
def t24176 : Card gx false := ⟨Group304.side24176,Group304.side24176_sound⟩
def t24177 : Card gx false := ⟨Group304.side24177,Group304.side24177_sound⟩
def t24178 : Card gy true := ⟨Group304.side24178,Group304.side24178_sound⟩
def t24179 : Card gy true := ⟨Group304.side24179,Group304.side24179_sound⟩
def t24180 : Card gx false := ⟨Group304.side24180,Group304.side24180_sound⟩
def t24181 : Card gx false := ⟨Group304.side24181,Group304.side24181_sound⟩
def t24182 : Card gx false := ⟨Group304.side24182,Group304.side24182_sound⟩
def t24183 : Card gx false := ⟨Group304.side24183,Group304.side24183_sound⟩
def t24184 : Card gx false := ⟨Group304.side24184,Group304.side24184_sound⟩
def t24185 : Card gx false := ⟨Group304.side24185,Group304.side24185_sound⟩
def t24186 : Card gy true := ⟨Group304.side24186,Group304.side24186_sound⟩
def t24187 : Card gx false := ⟨Group304.side24187,Group304.side24187_sound⟩
def t24188 : Card gx false := ⟨Group304.side24188,Group304.side24188_sound⟩
def t24189 : Card gy true := ⟨Group304.side24189,Group304.side24189_sound⟩
def t24190 : Card gx false := ⟨Group304.side24190,Group304.side24190_sound⟩
def t24191 : Card gx false := ⟨Group304.side24191,Group304.side24191_sound⟩
def t24192 : Card gx false := ⟨Group304.side24192,Group304.side24192_sound⟩
def t24193 : Card gx false := ⟨Group304.side24193,Group304.side24193_sound⟩
def t24194 : Card gx false := ⟨Group304.side24194,Group304.side24194_sound⟩
def t24195 : Card gx false := ⟨Group304.side24195,Group304.side24195_sound⟩
def t24196 : Card gx false := ⟨Group304.side24196,Group304.side24196_sound⟩
def t24197 : Card gx false := ⟨Group304.side24197,Group304.side24197_sound⟩
def t24198 : Card gx false := ⟨Group304.side24198,Group304.side24198_sound⟩
def t24199 : Card gx false := ⟨Group304.side24199,Group304.side24199_sound⟩
def t24200 : Card gy true := ⟨Group304.side24200,Group304.side24200_sound⟩
def t24201 : Card gx false := ⟨Group304.side24201,Group304.side24201_sound⟩
def t24202 : Card gy true := ⟨Group304.side24202,Group304.side24202_sound⟩
def t24203 : Card gx false := ⟨Group304.side24203,Group304.side24203_sound⟩
def t24204 : Card gx false := ⟨Group304.side24204,Group304.side24204_sound⟩
def t24205 : Card gx false := ⟨Group304.side24205,Group304.side24205_sound⟩
def t24206 : Card gx false := ⟨Group304.side24206,Group304.side24206_sound⟩
def t24207 : Card gy true := ⟨Group304.side24207,Group304.side24207_sound⟩
def t24208 : Card gy true := ⟨Group304.side24208,Group304.side24208_sound⟩
def t24209 : Card gx false := ⟨Group304.side24209,Group304.side24209_sound⟩
def t24210 : Card gx false := ⟨Group304.side24210,Group304.side24210_sound⟩
def t24211 : Card gy true := ⟨Group304.side24211,Group304.side24211_sound⟩
def t24212 : Card gy true := ⟨Group304.side24212,Group304.side24212_sound⟩
def t24213 : Card gx false := ⟨Group304.side24213,Group304.side24213_sound⟩
def t24214 : Card gx false := ⟨Group304.side24214,Group304.side24214_sound⟩
def t24215 : Card gy true := ⟨Group304.side24215,Group304.side24215_sound⟩
def t24216 : Card gy true := ⟨Group304.side24216,Group304.side24216_sound⟩
def t24217 : Card gx false := ⟨Group304.side24217,Group304.side24217_sound⟩
def t24218 : Card gx false := ⟨Group304.side24218,Group304.side24218_sound⟩
def t24219 : Card gy true := ⟨Group304.side24219,Group304.side24219_sound⟩
def t24220 : Card gy true := ⟨Group304.side24220,Group304.side24220_sound⟩
def t24221 : Card gx false := ⟨Group304.side24221,Group304.side24221_sound⟩
def t24222 : Card gx false := ⟨Group304.side24222,Group304.side24222_sound⟩
def t24223 : Card gx false := ⟨Group304.side24223,Group304.side24223_sound⟩
def t24224 : Card gx false := ⟨Group304.side24224,Group304.side24224_sound⟩
def t24225 : Card gx false := ⟨Group304.side24225,Group304.side24225_sound⟩
def t24226 : Card gx false := ⟨Group304.side24226,Group304.side24226_sound⟩
def t24227 : Card gx false := ⟨Group304.side24227,Group304.side24227_sound⟩
def t24228 : Card gx false := ⟨Group304.side24228,Group304.side24228_sound⟩
def t24229 : Card gx false := ⟨Group304.side24229,Group304.side24229_sound⟩
def t24230 : Card gx false := ⟨Group304.side24230,Group304.side24230_sound⟩
def t24231 : Card gx false := ⟨Group304.side24231,Group304.side24231_sound⟩
def t24232 : Card gx false := ⟨Group304.side24232,Group304.side24232_sound⟩
def t24233 : Card gx false := ⟨Group304.side24233,Group304.side24233_sound⟩
def t24234 : Card gx false := ⟨Group305.side24234,Group305.side24234_sound⟩
def t24235 : Card gx false := ⟨Group305.side24235,Group305.side24235_sound⟩
def t24236 : Card gx false := ⟨Group305.side24236,Group305.side24236_sound⟩
def t24237 : Card gx false := ⟨Group305.side24237,Group305.side24237_sound⟩
def t24238 : Card gx false := ⟨Group305.side24238,Group305.side24238_sound⟩
def t24239 : Card gx false := ⟨Group305.side24239,Group305.side24239_sound⟩
def t24240 : Card gx false := ⟨Group305.side24240,Group305.side24240_sound⟩
def t24241 : Card gx false := ⟨Group305.side24241,Group305.side24241_sound⟩
def t24242 : Card gx false := ⟨Group305.side24242,Group305.side24242_sound⟩
def t24243 : Card gx false := ⟨Group305.side24243,Group305.side24243_sound⟩
def t24244 : Card gx false := ⟨Group305.side24244,Group305.side24244_sound⟩
def t24245 : Card gx false := ⟨Group305.side24245,Group305.side24245_sound⟩
def t24246 : Card gx false := ⟨Group305.side24246,Group305.side24246_sound⟩
def t24247 : Card gx false := ⟨Group305.side24247,Group305.side24247_sound⟩
def t24248 : Card gx false := ⟨Group305.side24248,Group305.side24248_sound⟩
def t24249 : Card gx false := ⟨Group305.side24249,Group305.side24249_sound⟩
def t24250 : Card gx false := ⟨Group305.side24250,Group305.side24250_sound⟩
def t24251 : Card gx false := ⟨Group305.side24251,Group305.side24251_sound⟩
def t24252 : Card gx false := ⟨Group305.side24252,Group305.side24252_sound⟩
def t24253 : Card gx false := ⟨Group305.side24253,Group305.side24253_sound⟩
def t24254 : Card gx false := ⟨Group305.side24254,Group305.side24254_sound⟩
def t24255 : Card gy true := ⟨Group305.side24255,Group305.side24255_sound⟩
def t24256 : Card gy true := ⟨Group305.side24256,Group305.side24256_sound⟩
def t24257 : Card gy true := ⟨Group305.side24257,Group305.side24257_sound⟩
def t24258 : Card gy true := ⟨Group305.side24258,Group305.side24258_sound⟩
def t24259 : Card gx false := ⟨Group305.side24259,Group305.side24259_sound⟩
def t24260 : Card gx false := ⟨Group305.side24260,Group305.side24260_sound⟩
def t24261 : Card gx false := ⟨Group305.side24261,Group305.side24261_sound⟩
def t24262 : Card gx false := ⟨Group305.side24262,Group305.side24262_sound⟩
def t24263 : Card gx false := ⟨Group305.side24263,Group305.side24263_sound⟩
def t24264 : Card gx false := ⟨Group305.side24264,Group305.side24264_sound⟩
def t24265 : Card gx false := ⟨Group305.side24265,Group305.side24265_sound⟩
def t24266 : Card gx false := ⟨Group305.side24266,Group305.side24266_sound⟩
def t24267 : Card gx false := ⟨Group305.side24267,Group305.side24267_sound⟩
def t24268 : Card gx false := ⟨Group305.side24268,Group305.side24268_sound⟩
def t24269 : Card gx false := ⟨Group305.side24269,Group305.side24269_sound⟩
def t24270 : Card gx false := ⟨Group305.side24270,Group305.side24270_sound⟩
def t24271 : Card gx false := ⟨Group305.side24271,Group305.side24271_sound⟩
def t24272 : Card gx false := ⟨Group305.side24272,Group305.side24272_sound⟩
def t24273 : Card gx false := ⟨Group305.side24273,Group305.side24273_sound⟩
def t24274 : Card gx false := ⟨Group305.side24274,Group305.side24274_sound⟩
def t24275 : Card gx false := ⟨Group305.side24275,Group305.side24275_sound⟩
def t24276 : Card gx false := ⟨Group305.side24276,Group305.side24276_sound⟩
def t24277 : Card gx false := ⟨Group305.side24277,Group305.side24277_sound⟩
def t24278 : Card gy true := ⟨Group305.side24278,Group305.side24278_sound⟩
def t24279 : Card gy true := ⟨Group305.side24279,Group305.side24279_sound⟩
def t24280 : Card gx false := ⟨Group305.side24280,Group305.side24280_sound⟩
def t24281 : Card gx false := ⟨Group305.side24281,Group305.side24281_sound⟩
def t24282 : Card gx false := ⟨Group305.side24282,Group305.side24282_sound⟩
def t24283 : Card gx false := ⟨Group305.side24283,Group305.side24283_sound⟩
def t24284 : Card gx false := ⟨Group305.side24284,Group305.side24284_sound⟩
def t24285 : Card gx false := ⟨Group305.side24285,Group305.side24285_sound⟩
def t24286 : Card gy true := ⟨Group305.side24286,Group305.side24286_sound⟩
def t24287 : Card gy true := ⟨Group305.side24287,Group305.side24287_sound⟩
def t24288 : Card gx false := ⟨Group305.side24288,Group305.side24288_sound⟩
def t24289 : Card gx false := ⟨Group305.side24289,Group305.side24289_sound⟩
def t24290 : Card gx false := ⟨Group305.side24290,Group305.side24290_sound⟩
def t24291 : Card gx false := ⟨Group305.side24291,Group305.side24291_sound⟩
def t24292 : Card gx false := ⟨Group305.side24292,Group305.side24292_sound⟩
def t24293 : Card gy true := ⟨Group305.side24293,Group305.side24293_sound⟩
def t24294 : Card gy true := ⟨Group305.side24294,Group305.side24294_sound⟩
def t24295 : Card gx false := ⟨Group305.side24295,Group305.side24295_sound⟩
def t24296 : Card gx false := ⟨Group305.side24296,Group305.side24296_sound⟩
def t24297 : Card gy true := ⟨Group305.side24297,Group305.side24297_sound⟩
def t24298 : Card gy true := ⟨Group305.side24298,Group305.side24298_sound⟩
def t24299 : Card gy true := ⟨Group305.side24299,Group305.side24299_sound⟩
def t24300 : Card gy true := ⟨Group305.side24300,Group305.side24300_sound⟩
def t24301 : Card gy true := ⟨Group305.side24301,Group305.side24301_sound⟩
def t24302 : Card gy true := ⟨Group305.side24302,Group305.side24302_sound⟩
def t24303 : Card gx false := ⟨Group305.side24303,Group305.side24303_sound⟩
def t24304 : Card gx false := ⟨Group305.side24304,Group305.side24304_sound⟩
def t24305 : Card gy true := ⟨Group305.side24305,Group305.side24305_sound⟩
def t24306 : Card gy true := ⟨Group305.side24306,Group305.side24306_sound⟩
def t24307 : Card gx false := ⟨Group305.side24307,Group305.side24307_sound⟩
def t24308 : Card gx false := ⟨Group305.side24308,Group305.side24308_sound⟩
def t24309 : Card gx false := ⟨Group305.side24309,Group305.side24309_sound⟩
def t24310 : Card gx false := ⟨Group305.side24310,Group305.side24310_sound⟩
def t24311 : Card gx false := ⟨Group305.side24311,Group305.side24311_sound⟩
def t24312 : Card gy true := ⟨Group305.side24312,Group305.side24312_sound⟩
def t24313 : Card gy true := ⟨Group305.side24313,Group305.side24313_sound⟩
def t24314 : Card gy true := ⟨Group305.side24314,Group305.side24314_sound⟩
def t24315 : Card gy true := ⟨Group305.side24315,Group305.side24315_sound⟩
def t24316 : Card gy true := ⟨Group305.side24316,Group305.side24316_sound⟩
def t24317 : Card gy true := ⟨Group305.side24317,Group305.side24317_sound⟩
def t24318 : Card gx false := ⟨Group305.side24318,Group305.side24318_sound⟩
def t24319 : Card gx false := ⟨Group305.side24319,Group305.side24319_sound⟩
def t24320 : Card gx false := ⟨Group305.side24320,Group305.side24320_sound⟩
def t24321 : Card gx false := ⟨Group305.side24321,Group305.side24321_sound⟩
def t24322 : Card gx false := ⟨Group305.side24322,Group305.side24322_sound⟩
def t24323 : Card gx false := ⟨Group305.side24323,Group305.side24323_sound⟩
def t24324 : Card gx false := ⟨Group305.side24324,Group305.side24324_sound⟩
def t24325 : Card gx false := ⟨Group305.side24325,Group305.side24325_sound⟩
def t24326 : Card gx false := ⟨Group305.side24326,Group305.side24326_sound⟩
def t24327 : Card gx false := ⟨Group305.side24327,Group305.side24327_sound⟩
def t24328 : Card gx false := ⟨Group305.side24328,Group305.side24328_sound⟩
def t24329 : Card gx false := ⟨Group305.side24329,Group305.side24329_sound⟩
def t24330 : Card gy true := ⟨Group306.side24330,Group306.side24330_sound⟩
def t24331 : Card gy true := ⟨Group306.side24331,Group306.side24331_sound⟩
def t24332 : Card gx false := ⟨Group306.side24332,Group306.side24332_sound⟩
def t24333 : Card gy true := ⟨Group306.side24333,Group306.side24333_sound⟩
def t24334 : Card gy true := ⟨Group306.side24334,Group306.side24334_sound⟩
def t24335 : Card gx false := ⟨Group306.side24335,Group306.side24335_sound⟩
def t24336 : Card gx false := ⟨Group306.side24336,Group306.side24336_sound⟩
def t24337 : Card gx false := ⟨Group306.side24337,Group306.side24337_sound⟩
def t24338 : Card gx false := ⟨Group306.side24338,Group306.side24338_sound⟩
def t24339 : Card gx false := ⟨Group306.side24339,Group306.side24339_sound⟩
def t24340 : Card gx false := ⟨Group306.side24340,Group306.side24340_sound⟩
def t24341 : Card gx false := ⟨Group306.side24341,Group306.side24341_sound⟩
def t24342 : Card gx false := ⟨Group306.side24342,Group306.side24342_sound⟩
def t24343 : Card gy true := ⟨Group306.side24343,Group306.side24343_sound⟩
def t24344 : Card gy true := ⟨Group306.side24344,Group306.side24344_sound⟩
def t24345 : Card gy true := ⟨Group306.side24345,Group306.side24345_sound⟩
def t24346 : Card gx false := ⟨Group306.side24346,Group306.side24346_sound⟩
def t24347 : Card gy true := ⟨Group306.side24347,Group306.side24347_sound⟩
def t24348 : Card gy true := ⟨Group306.side24348,Group306.side24348_sound⟩
def t24349 : Card gy true := ⟨Group306.side24349,Group306.side24349_sound⟩
def t24350 : Card gx false := ⟨Group306.side24350,Group306.side24350_sound⟩
def t24351 : Card gx false := ⟨Group306.side24351,Group306.side24351_sound⟩
def t24352 : Card gy true := ⟨Group306.side24352,Group306.side24352_sound⟩
def t24353 : Card gy true := ⟨Group306.side24353,Group306.side24353_sound⟩
def t24354 : Card gy true := ⟨Group306.side24354,Group306.side24354_sound⟩
def t24355 : Card gy true := ⟨Group306.side24355,Group306.side24355_sound⟩
def t24356 : Card gy true := ⟨Group306.side24356,Group306.side24356_sound⟩
def t24357 : Card gy true := ⟨Group306.side24357,Group306.side24357_sound⟩
def t24358 : Card gx false := ⟨Group306.side24358,Group306.side24358_sound⟩
def t24359 : Card gx false := ⟨Group306.side24359,Group306.side24359_sound⟩
def t24360 : Card gx false := ⟨Group306.side24360,Group306.side24360_sound⟩
def t24361 : Card gy true := ⟨Group306.side24361,Group306.side24361_sound⟩
def t24362 : Card gy true := ⟨Group306.side24362,Group306.side24362_sound⟩
def t24363 : Card gy true := ⟨Group306.side24363,Group306.side24363_sound⟩
def t24364 : Card gy true := ⟨Group306.side24364,Group306.side24364_sound⟩
def t24365 : Card gy true := ⟨Group306.side24365,Group306.side24365_sound⟩
def t24366 : Card gy true := ⟨Group306.side24366,Group306.side24366_sound⟩
def t24367 : Card gy true := ⟨Group306.side24367,Group306.side24367_sound⟩
def t24368 : Card gy true := ⟨Group306.side24368,Group306.side24368_sound⟩
def t24369 : Card gx false := ⟨Group306.side24369,Group306.side24369_sound⟩
def t24370 : Card gy true := ⟨Group306.side24370,Group306.side24370_sound⟩
def t24371 : Card gy true := ⟨Group306.side24371,Group306.side24371_sound⟩
def t24372 : Card gy true := ⟨Group306.side24372,Group306.side24372_sound⟩
def t24373 : Card gy true := ⟨Group306.side24373,Group306.side24373_sound⟩
def t24374 : Card gy true := ⟨Group306.side24374,Group306.side24374_sound⟩
def t24375 : Card gy true := ⟨Group306.side24375,Group306.side24375_sound⟩
def t24376 : Card gx false := ⟨Group306.side24376,Group306.side24376_sound⟩
def t24377 : Card gy true := ⟨Group306.side24377,Group306.side24377_sound⟩
def t24378 : Card gy true := ⟨Group306.side24378,Group306.side24378_sound⟩
def t24379 : Card gy true := ⟨Group306.side24379,Group306.side24379_sound⟩
def t24380 : Card gy true := ⟨Group306.side24380,Group306.side24380_sound⟩
def t24381 : Card gy true := ⟨Group306.side24381,Group306.side24381_sound⟩
def t24382 : Card gy true := ⟨Group306.side24382,Group306.side24382_sound⟩
def t24383 : Card gx false := ⟨Group306.side24383,Group306.side24383_sound⟩
def t24384 : Card gx false := ⟨Group306.side24384,Group306.side24384_sound⟩
def t24385 : Card gx false := ⟨Group306.side24385,Group306.side24385_sound⟩
def t24386 : Card gx false := ⟨Group306.side24386,Group306.side24386_sound⟩
def t24387 : Card gx false := ⟨Group306.side24387,Group306.side24387_sound⟩
def t24388 : Card gx false := ⟨Group306.side24388,Group306.side24388_sound⟩
def t24389 : Card gx false := ⟨Group306.side24389,Group306.side24389_sound⟩
def t24390 : Card gx false := ⟨Group306.side24390,Group306.side24390_sound⟩
def t24391 : Card gx false := ⟨Group306.side24391,Group306.side24391_sound⟩
def t24392 : Card gx false := ⟨Group306.side24392,Group306.side24392_sound⟩
def t24393 : Card gx false := ⟨Group306.side24393,Group306.side24393_sound⟩
def t24394 : Card gx false := ⟨Group306.side24394,Group306.side24394_sound⟩
def t24395 : Card gx false := ⟨Group306.side24395,Group306.side24395_sound⟩
def t24396 : Card gx false := ⟨Group306.side24396,Group306.side24396_sound⟩
def t24397 : Card gx false := ⟨Group306.side24397,Group306.side24397_sound⟩
def t24398 : Card gx false := ⟨Group306.side24398,Group306.side24398_sound⟩
def t24399 : Card gx false := ⟨Group306.side24399,Group306.side24399_sound⟩
def t24400 : Card gx false := ⟨Group306.side24400,Group306.side24400_sound⟩
def t24401 : Card gx false := ⟨Group306.side24401,Group306.side24401_sound⟩
def t24402 : Card gx false := ⟨Group306.side24402,Group306.side24402_sound⟩
def t24403 : Card gx false := ⟨Group306.side24403,Group306.side24403_sound⟩
def t24404 : Card gx false := ⟨Group306.side24404,Group306.side24404_sound⟩
def t24405 : Card gx false := ⟨Group306.side24405,Group306.side24405_sound⟩
def t24406 : Card gy true := ⟨Group306.side24406,Group306.side24406_sound⟩
def t24407 : Card gy true := ⟨Group306.side24407,Group306.side24407_sound⟩
def t24408 : Card gy true := ⟨Group306.side24408,Group306.side24408_sound⟩
def t24409 : Card gy true := ⟨Group306.side24409,Group306.side24409_sound⟩
def t24410 : Card gy true := ⟨Group306.side24410,Group306.side24410_sound⟩
def t24411 : Card gy true := ⟨Group306.side24411,Group306.side24411_sound⟩
def t24412 : Card gy true := ⟨Group306.side24412,Group306.side24412_sound⟩
def t24413 : Card gy true := ⟨Group306.side24413,Group306.side24413_sound⟩
def t24414 : Card gx false := ⟨Group306.side24414,Group306.side24414_sound⟩
def t24415 : Card gy true := ⟨Group306.side24415,Group306.side24415_sound⟩
def t24416 : Card gy true := ⟨Group306.side24416,Group306.side24416_sound⟩
def t24417 : Card gx false := ⟨Group306.side24417,Group306.side24417_sound⟩
def t24418 : Card gx false := ⟨Group306.side24418,Group306.side24418_sound⟩
def t24419 : Card gx false := ⟨Group306.side24419,Group306.side24419_sound⟩
def t24420 : Card gx false := ⟨Group306.side24420,Group306.side24420_sound⟩
def t24421 : Card gx false := ⟨Group307.side24421,Group307.side24421_sound⟩
def t24422 : Card gy true := ⟨Group307.side24422,Group307.side24422_sound⟩
def t24423 : Card gy true := ⟨Group307.side24423,Group307.side24423_sound⟩
def t24424 : Card gy true := ⟨Group307.side24424,Group307.side24424_sound⟩
def t24425 : Card gy true := ⟨Group307.side24425,Group307.side24425_sound⟩
def t24426 : Card gy true := ⟨Group307.side24426,Group307.side24426_sound⟩
def t24427 : Card gy true := ⟨Group307.side24427,Group307.side24427_sound⟩
def t24428 : Card gy true := ⟨Group307.side24428,Group307.side24428_sound⟩
def t24429 : Card gy true := ⟨Group307.side24429,Group307.side24429_sound⟩
def t24430 : Card gy true := ⟨Group307.side24430,Group307.side24430_sound⟩
def t24431 : Card gy true := ⟨Group307.side24431,Group307.side24431_sound⟩
def t24432 : Card gy true := ⟨Group307.side24432,Group307.side24432_sound⟩
def t24433 : Card gy true := ⟨Group307.side24433,Group307.side24433_sound⟩
def t24434 : Card gy true := ⟨Group307.side24434,Group307.side24434_sound⟩
def t24435 : Card gy true := ⟨Group307.side24435,Group307.side24435_sound⟩
def t24436 : Card gx false := ⟨Group307.side24436,Group307.side24436_sound⟩
def t24437 : Card gx false := ⟨Group307.side24437,Group307.side24437_sound⟩
def t24438 : Card gy true := ⟨Group307.side24438,Group307.side24438_sound⟩
def t24439 : Card gy true := ⟨Group307.side24439,Group307.side24439_sound⟩
def t24440 : Card gy true := ⟨Group307.side24440,Group307.side24440_sound⟩
def t24441 : Card gy true := ⟨Group307.side24441,Group307.side24441_sound⟩
def t24442 : Card gx false := ⟨Group307.side24442,Group307.side24442_sound⟩
def t24443 : Card gx false := ⟨Group307.side24443,Group307.side24443_sound⟩
def t24444 : Card gx false := ⟨Group307.side24444,Group307.side24444_sound⟩
def t24445 : Card gx false := ⟨Group307.side24445,Group307.side24445_sound⟩
def t24446 : Card gy true := ⟨Group307.side24446,Group307.side24446_sound⟩
def t24447 : Card gy true := ⟨Group307.side24447,Group307.side24447_sound⟩
def t24448 : Card gx false := ⟨Group307.side24448,Group307.side24448_sound⟩
def t24449 : Card gx false := ⟨Group307.side24449,Group307.side24449_sound⟩
def t24450 : Card gy true := ⟨Group307.side24450,Group307.side24450_sound⟩
def t24451 : Card gy true := ⟨Group307.side24451,Group307.side24451_sound⟩
def t24452 : Card gy true := ⟨Group307.side24452,Group307.side24452_sound⟩
def t24453 : Card gy true := ⟨Group307.side24453,Group307.side24453_sound⟩
def t24454 : Card gy true := ⟨Group307.side24454,Group307.side24454_sound⟩
def t24455 : Card gy true := ⟨Group307.side24455,Group307.side24455_sound⟩
def t24456 : Card gy true := ⟨Group307.side24456,Group307.side24456_sound⟩
def t24457 : Card gy true := ⟨Group307.side24457,Group307.side24457_sound⟩
def t24458 : Card gy true := ⟨Group307.side24458,Group307.side24458_sound⟩
def t24459 : Card gy true := ⟨Group307.side24459,Group307.side24459_sound⟩
def t24460 : Card gy true := ⟨Group307.side24460,Group307.side24460_sound⟩
def t24461 : Card gy true := ⟨Group307.side24461,Group307.side24461_sound⟩
def t24462 : Card gy true := ⟨Group307.side24462,Group307.side24462_sound⟩
def t24463 : Card gy true := ⟨Group307.side24463,Group307.side24463_sound⟩
def t24464 : Card gx false := ⟨Group307.side24464,Group307.side24464_sound⟩
def t24465 : Card gx false := ⟨Group307.side24465,Group307.side24465_sound⟩
def t24466 : Card gx false := ⟨Group307.side24466,Group307.side24466_sound⟩
def t24467 : Card gx false := ⟨Group307.side24467,Group307.side24467_sound⟩
def t24468 : Card gx false := ⟨Group307.side24468,Group307.side24468_sound⟩
def t24469 : Card gx false := ⟨Group307.side24469,Group307.side24469_sound⟩
def t24470 : Card gx false := ⟨Group307.side24470,Group307.side24470_sound⟩
def t24471 : Card gx false := ⟨Group307.side24471,Group307.side24471_sound⟩
def t24472 : Card gx false := ⟨Group307.side24472,Group307.side24472_sound⟩
def t24473 : Card gx false := ⟨Group307.side24473,Group307.side24473_sound⟩
def t24474 : Card gx false := ⟨Group307.side24474,Group307.side24474_sound⟩
def t24475 : Card gx false := ⟨Group307.side24475,Group307.side24475_sound⟩
def t24476 : Card gx false := ⟨Group307.side24476,Group307.side24476_sound⟩
def t24477 : Card gx false := ⟨Group307.side24477,Group307.side24477_sound⟩
def t24478 : Card gx false := ⟨Group307.side24478,Group307.side24478_sound⟩
def t24479 : Card gx false := ⟨Group307.side24479,Group307.side24479_sound⟩
def t24480 : Card gx false := ⟨Group307.side24480,Group307.side24480_sound⟩
def t24481 : Card gx false := ⟨Group307.side24481,Group307.side24481_sound⟩
def t24482 : Card gx false := ⟨Group307.side24482,Group307.side24482_sound⟩
def t24483 : Card gx false := ⟨Group307.side24483,Group307.side24483_sound⟩
def t24484 : Card gx false := ⟨Group307.side24484,Group307.side24484_sound⟩
def t24485 : Card gx false := ⟨Group307.side24485,Group307.side24485_sound⟩
def t24486 : Card gx false := ⟨Group307.side24486,Group307.side24486_sound⟩
def t24487 : Card gx false := ⟨Group307.side24487,Group307.side24487_sound⟩
def t24488 : Card gx false := ⟨Group307.side24488,Group307.side24488_sound⟩
def t24489 : Card gx false := ⟨Group307.side24489,Group307.side24489_sound⟩
def t24490 : Card gx false := ⟨Group307.side24490,Group307.side24490_sound⟩
def t24491 : Card gx false := ⟨Group307.side24491,Group307.side24491_sound⟩
def t24492 : Card gx false := ⟨Group307.side24492,Group307.side24492_sound⟩
def t24493 : Card gy true := ⟨Group307.side24493,Group307.side24493_sound⟩
def t24494 : Card gy true := ⟨Group307.side24494,Group307.side24494_sound⟩
def t24495 : Card gx false := ⟨Group307.side24495,Group307.side24495_sound⟩
def t24496 : Card gx false := ⟨Group307.side24496,Group307.side24496_sound⟩
def t24497 : Card gx false := ⟨Group307.side24497,Group307.side24497_sound⟩
def t24498 : Card gx false := ⟨Group307.side24498,Group307.side24498_sound⟩
def t24499 : Card gx false := ⟨Group307.side24499,Group307.side24499_sound⟩
def t24500 : Card gx false := ⟨Group307.side24500,Group307.side24500_sound⟩
def t24501 : Card gx false := ⟨Group307.side24501,Group307.side24501_sound⟩
def t24502 : Card gx false := ⟨Group307.side24502,Group307.side24502_sound⟩
def t24503 : Card gx false := ⟨Group307.side24503,Group307.side24503_sound⟩
def t24504 : Card gy true := ⟨Group307.side24504,Group307.side24504_sound⟩
def t24505 : Card gx false := ⟨Group307.side24505,Group307.side24505_sound⟩
def t24506 : Card gy true := ⟨Group307.side24506,Group307.side24506_sound⟩
def t24507 : Card gx false := ⟨Group307.side24507,Group307.side24507_sound⟩
def t24508 : Card gx false := ⟨Group307.side24508,Group307.side24508_sound⟩
def t24509 : Card gx false := ⟨Group307.side24509,Group307.side24509_sound⟩
def t24510 : Card gx false := ⟨Group307.side24510,Group307.side24510_sound⟩
def t24511 : Card gx false := ⟨Group307.side24511,Group307.side24511_sound⟩
def t24512 : Card gx false := ⟨Group307.side24512,Group307.side24512_sound⟩
def t24513 : Card gy true := ⟨Group307.side24513,Group307.side24513_sound⟩
def t24514 : Card gy true := ⟨Group307.side24514,Group307.side24514_sound⟩
def t24515 : Card gy true := ⟨Group307.side24515,Group307.side24515_sound⟩
def t24516 : Card gy true := ⟨Group307.side24516,Group307.side24516_sound⟩
def t24517 : Card gy true := ⟨Group307.side24517,Group307.side24517_sound⟩
def t24518 : Card gy true := ⟨Group307.side24518,Group307.side24518_sound⟩
def t24519 : Card gy true := ⟨Group307.side24519,Group307.side24519_sound⟩
def t24520 : Card gy true := ⟨Group307.side24520,Group307.side24520_sound⟩
def t24521 : Card gy true := ⟨Group307.side24521,Group307.side24521_sound⟩
def t24522 : Card gy true := ⟨Group307.side24522,Group307.side24522_sound⟩
def t24523 : Card gy true := ⟨Group307.side24523,Group307.side24523_sound⟩
def t24524 : Card gy true := ⟨Group307.side24524,Group307.side24524_sound⟩
def t24525 : Card gy true := ⟨Group307.side24525,Group307.side24525_sound⟩
def t24526 : Card gy true := ⟨Group307.side24526,Group307.side24526_sound⟩
def t24527 : Card gy true := ⟨Group307.side24527,Group307.side24527_sound⟩
def t24528 : Card gy true := ⟨Group307.side24528,Group307.side24528_sound⟩
def t24529 : Card gy true := ⟨Group307.side24529,Group307.side24529_sound⟩
def t24530 : Card gy true := ⟨Group307.side24530,Group307.side24530_sound⟩
def t24531 : Card gy true := ⟨Group307.side24531,Group307.side24531_sound⟩
def t24532 : Card gy true := ⟨Group307.side24532,Group307.side24532_sound⟩
def t24533 : Card gy true := ⟨Group307.side24533,Group307.side24533_sound⟩
def t24534 : Card gy true := ⟨Group307.side24534,Group307.side24534_sound⟩
def t24535 : Card gy true := ⟨Group307.side24535,Group307.side24535_sound⟩
def t24536 : Card gy true := ⟨Group307.side24536,Group307.side24536_sound⟩
def t24537 : Card gy true := ⟨Group307.side24537,Group307.side24537_sound⟩
def t24538 : Card gy true := ⟨Group307.side24538,Group307.side24538_sound⟩
def t24539 : Card gx false := ⟨Group307.side24539,Group307.side24539_sound⟩
def t24540 : Card gx false := ⟨Group307.side24540,Group307.side24540_sound⟩
def t24541 : Card gx false := ⟨Group307.side24541,Group307.side24541_sound⟩
def t24542 : Card gy true := ⟨Group308.side24542,Group308.side24542_sound⟩
def t24543 : Card gy true := ⟨Group308.side24543,Group308.side24543_sound⟩
def t24544 : Card gy true := ⟨Group308.side24544,Group308.side24544_sound⟩
def t24545 : Card gy true := ⟨Group308.side24545,Group308.side24545_sound⟩
def t24546 : Card gx false := ⟨Group308.side24546,Group308.side24546_sound⟩
def t24547 : Card gx false := ⟨Group308.side24547,Group308.side24547_sound⟩
def t24548 : Card gx false := ⟨Group308.side24548,Group308.side24548_sound⟩
def t24549 : Card gx false := ⟨Group308.side24549,Group308.side24549_sound⟩

def tree11 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 377500000000000000000000000
(.left false 250000000000000000000000000
(.right false 188750000000000000000000000
(.stop 47 t24055 t24056)
(.stop 63 t24055 t24057))
(.right false 188750000000000000000000000
(.left false 375000000000000000000000000
(.stop 47 t24058 t24056)
(.stop 63 t24059 t24056))
(.left false 375000000000000000000000000
(.stop 95 t24058 t24057)
(.right false 283125000000000000000000000
(.stop 63 t24059 t24060)
(.stop 63 t24059 t24061)))))
(.left false 250000000000000000000000000
(.right false 566250000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t24062 t24063)
(.stop 95 t24064 t24063))
(.left false 125000000000000000000000000
(.stop 63 t24062 t24065)
(.stop 95 t24064 t24065)))
(.right false 566250000000000000000000000
(.left false 375000000000000000000000000
(.right true 176250000000000000000000000
(.stop 63 t24058 t24067)
(.stop 95 t24058 t24066))
(.right true 176250000000000000000000000
(.stop 63 t24059 t24067)
(.left true 176250000000000000000000000
(.stop 63 t24069 t24066)
(.stop 95 t24068 t24066))))
(.left false 375000000000000000000000000
(.right true 176250000000000000000000000
(.stop 63 t24058 t24071)
(.stop 95 t24058 t24070))
(.right true 176250000000000000000000000
(.stop 63 t24059 t24071)
(.left true 176250000000000000000000000
(.stop 63 t24069 t24070)
(.stop 95 t24068 t24070)))))))
(.right false 377500000000000000000000000
(.left false 750000000000000000000000000
(.right false 188750000000000000000000000
(.left false 625000000000000000000000000
(.stop 63 t24072 t24056)
(.stop 63 t24073 t24056))
(.right false 283125000000000000000000000
(.left false 625000000000000000000000000
(.stop 63 t24072 t24060)
(.stop 63 t24073 t24060))
(.left true 176250000000000000000000000
(.stop 63 t24076 t24061)
(.left false 625000000000000000000000000
(.stop 63 t24074 t24061)
(.stop 63 t24075 t24061)))))
(.right false 188750000000000000000000000
(.left false 875000000000000000000000000
(.stop 63 t24077 t24056)
(.stop 63 t24078 t24056))
(.right false 283125000000000000000000000
(.left true 176250000000000000000000000
(.stop 63 t24080 t24060)
(.stop 95 t24079 t24060))
(.left true 176250000000000000000000000
(.stop 95 t24080 t24061)
(.right true 176250000000000000000000000
(.stop 63 t24079 t24082)
(.stop 95 t24079 t24081))))))
(.left false 750000000000000000000000000
(.right false 566250000000000000000000000
(.right true 176250000000000000000000000
(.left true 176250000000000000000000000
(.stop 95 t24076 t24067)
(.left false 625000000000000000000000000
(.stop 63 t24074 t24067)
(.stop 95 t24075 t24067)))
(.left true 176250000000000000000000000
(.right false 471875000000000000000000000
(.stop 63 t24076 t24083)
(.stop 95 t24076 t24084))
(.left false 625000000000000000000000000
(.stop 95 t24074 t24066)
(.right false 471875000000000000000000000
(.stop 63 t24075 t24083)
(.stop 95 t24075 t24084)))))
(.right true 176250000000000000000000000
(.left true 176250000000000000000000000
(.stop 95 t24076 t24071)
(.left false 625000000000000000000000000
(.stop 63 t24074 t24071)
(.stop 63 t24075 t24071)))
(.left true 176250000000000000000000000
(.left true 102812500000000000000000000
(.stop 63 t24088 t24070)
(.stop 95 t24087 t24070))
(.left false 625000000000000000000000000
(.stop 95 t24074 t24070)
(.right true 220312500000000000000000000
(.stop 95 t24075 t24086)
(.stop 95 t24075 t24085))))))
(.right false 566250000000000000000000000
(.right true 176250000000000000000000000
(.left true 176250000000000000000000000
(.stop 95 t24080 t24067)
(.right true 102812500000000000000000000
(.stop 63 t24079 t24092)
(.stop 95 t24079 t24091)))
(.left true 176250000000000000000000000
(.right false 471875000000000000000000000
(.stop 63 t24080 t24083)
(.stop 95 t24080 t24084))
(.right false 471875000000000000000000000
(.stop 95 t24079 t24083)
(.left false 875000000000000000000000000
(.stop 95 t24089 t24084)
(.stop 95 t24090 t24084)))))
(.right true 176250000000000000000000000
(.left true 176250000000000000000000000
(.stop 95 t24080 t24071)
(.right true 102812500000000000000000000
(.stop 63 t24079 t24098)
(.stop 95 t24079 t24097)))
(.left true 176250000000000000000000000
(.left true 102812500000000000000000000
(.stop 63 t24096 t24070)
(.stop 95 t24095 t24070))
(.right true 220312500000000000000000000
(.stop 95 t24079 t24086)
(.left true 220312500000000000000000000
(.stop 95 t24094 t24085)
(.stop 127 t24093 t24085)))))))))

theorem tree11_ok : Route.test 92 359 60097701386406 tree11 x1 y1 = true := by
  decide +kernel

def tree10 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 377500000000000000000000000
(.left false 250000000000000000000000000
(.right false 188750000000000000000000000
(.stop 47 t24055 t24099)
(.right false 283125000000000000000000000
(.stop 63 t24055 t24100)
(.stop 63 t24055 t24101)))
(.right false 188750000000000000000000000
(.left false 375000000000000000000000000
(.stop 63 t24058 t24099)
(.stop 63 t24059 t24099))
(.left false 375000000000000000000000000
(.right false 283125000000000000000000000
(.stop 63 t24058 t24100)
(.stop 63 t24058 t24101))
(.right false 283125000000000000000000000
(.stop 63 t24059 t24100)
(.stop 95 t24059 t24101)))))
(.right false 566250000000000000000000000
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.stop 95 t24062 t24102)
(.right false 471875000000000000000000000
(.stop 63 t24064 t24103)
(.stop 63 t24064 t24104)))
(.left false 375000000000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t24058 t24103)
(.stop 127 t24058 t24104))
(.right false 471875000000000000000000000
(.left true 176250000000000000000000000
(.stop 63 t24069 t24103)
(.stop 95 t24068 t24103))
(.left true 176250000000000000000000000
(.stop 95 t24069 t24104)
(.stop 95 t24068 t24104)))))
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t24062 t24105)
(.stop 191 t24064 t24105))
(.left false 375000000000000000000000000
(.left true 176250000000000000000000000
(.stop 95 t24108 t24105)
(.left false 312500000000000000000000000
(.stop 95 t24106 t24105)
(.stop 95 t24107 t24105)))
(.left true 176250000000000000000000000
(.stop 127 t24069 t24105)
(.right false 660625000000000000000000000
(.stop 95 t24068 t24109)
(.stop 95 t24068 t24110)))))))
(.right false 377500000000000000000000000
(.left false 750000000000000000000000000
(.right false 188750000000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t24072 t24099)
(.right false 94375000000000000000000000
(.stop 63 t24073 t24111)
(.stop 63 t24073 t24112)))
(.right false 283125000000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t24072 t24100)
(.left true 176250000000000000000000000
(.stop 63 t24113 t24100)
(.stop 95 t24075 t24100)))
(.left true 176250000000000000000000000
(.left false 625000000000000000000000000
(.stop 63 t24114 t24101)
(.stop 63 t24113 t24101))
(.left false 625000000000000000000000000
(.stop 95 t24074 t24101)
(.stop 95 t24075 t24101)))))
(.right false 188750000000000000000000000
(.right false 94375000000000000000000000
(.left false 875000000000000000000000000
(.stop 63 t24077 t24111)
(.stop 63 t24078 t24111))
(.left false 875000000000000000000000000
(.stop 95 t24077 t24112)
(.stop 95 t24078 t24112)))
(.right false 283125000000000000000000000
(.left true 176250000000000000000000000
(.stop 95 t24080 t24100)
(.left false 875000000000000000000000000
(.stop 95 t24089 t24100)
(.stop 95 t24090 t24100)))
(.left true 176250000000000000000000000
(.stop 159 t24080 t24101)
(.left false 875000000000000000000000000
(.stop 95 t24089 t24101)
(.stop 95 t24090 t24101))))))
(.left false 750000000000000000000000000
(.right false 566250000000000000000000000
(.left true 176250000000000000000000000
(.right false 471875000000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t24114 t24103)
(.stop 95 t24113 t24103))
(.left false 625000000000000000000000000
(.stop 95 t24114 t24104)
(.stop 95 t24113 t24104)))
(.right false 471875000000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t24074 t24103)
(.stop 95 t24075 t24103))
(.left false 625000000000000000000000000
(.stop 95 t24074 t24104)
(.stop 95 t24075 t24104))))
(.left true 176250000000000000000000000
(.left true 102812500000000000000000000
(.stop 95 t24088 t24105)
(.left false 625000000000000000000000000
(.stop 95 t24115 t24105)
(.stop 95 t24116 t24105)))
(.left false 625000000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t24074 t24109)
(.stop 95 t24074 t24110))
(.right false 660625000000000000000000000
(.stop 95 t24075 t24109)
(.stop 95 t24075 t24110)))))
(.right false 566250000000000000000000000
(.left true 176250000000000000000000000
(.right false 471875000000000000000000000
(.left true 102812500000000000000000000
(.stop 63 t24096 t24103)
(.stop 95 t24095 t24103))
(.left true 102812500000000000000000000
(.stop 63 t24096 t24104)
(.stop 95 t24095 t24104)))
(.right false 471875000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t24089 t24103)
(.stop 95 t24090 t24103))
(.left false 875000000000000000000000000
(.stop 95 t24089 t24104)
(.stop 127 t24090 t24104))))
(.left true 176250000000000000000000000
(.left true 102812500000000000000000000
(.stop 95 t24096 t24105)
(.left false 875000000000000000000000000
(.stop 95 t24117 t24105)
(.stop 95 t24118 t24105)))
(.right false 660625000000000000000000000
(.left false 875000000000000000000000000
(.stop 127 t24089 t24109)
(.stop 127 t24090 t24109))
(.left true 220312500000000000000000000
(.stop 127 t24094 t24110)
(.stop 159 t24093 t24110))))))))

theorem tree10_ok : Route.test 92 359 60097701386406 tree10 x1 y0 = true := by
  decide +kernel

def tree01 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1426250000000000000000000000
(.left false 250000000000000000000000000
(.right false 377500000000000000000000000
(.left true 532812500000000000000000000
(.right false 188750000000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t24119 t24056)
(.stop 47 t24120 t24056))
(.left false 125000000000000000000000000
(.stop 95 t24119 t24057)
(.left true 309453125000000000000000000
(.stop 63 t24121 t24057)
(.stop 95 t24122 t24057))))
(.left true 905078125000000000000000000
(.left false 125000000000000000000000000
(.right false 188750000000000000000000000
(.stop 47 t24123 t24056)
(.stop 47 t24123 t24057))
(.right false 188750000000000000000000000
(.stop 47 t24124 t24056)
(.stop 63 t24124 t24057)))
(.left false 125000000000000000000000000
(.stop 31 t24125 t24126)
(.stop 47 t24127 t24126))))
(.left true 532812500000000000000000000
(.right false 566250000000000000000000000
(.left false 125000000000000000000000000
(.left true 309453125000000000000000000
(.stop 63 t24128 t24063)
(.stop 95 t24129 t24063))
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.stop 63 t24121 t24067)
(.stop 63 t24121 t24066))
(.left true 402519531250000000000000000
(.right true 176250000000000000000000000
(.stop 47 t24130 t24067)
(.stop 63 t24130 t24066))
(.stop 95 t24131 t24063))))
(.left false 125000000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t24128 t24065)
(.left true 402519531250000000000000000
(.stop 63 t24132 t24065)
(.stop 63 t24133 t24065)))
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.stop 63 t24121 t24071)
(.stop 95 t24121 t24070))
(.left true 402519531250000000000000000
(.right true 176250000000000000000000000
(.stop 63 t24130 t24071)
(.stop 95 t24130 t24070))
(.right true 176250000000000000000000000
(.stop 47 t24131 t24071)
(.stop 95 t24131 t24070))))))
(.left true 905078125000000000000000000
(.right false 566250000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t24123 t24063)
(.left true 700332031250000000000000000
(.stop 63 t24134 t24063)
(.stop 47 t24135 t24063)))
(.left false 125000000000000000000000000
(.left true 700332031250000000000000000
(.stop 63 t24136 t24065)
(.stop 47 t24137 t24065))
(.left true 700332031250000000000000000
(.left false 187500000000000000000000000
(.stop 47 t24138 t24065)
(.stop 63 t24139 t24065))
(.stop 47 t24135 t24065))))
(.left false 125000000000000000000000000
(.right false 566250000000000000000000000
(.stop 47 t24125 t24063)
(.stop 47 t24125 t24065))
(.right false 566250000000000000000000000
(.stop 47 t24127 t24063)
(.left true 1147050781250000000000000000
(.stop 47 t24140 t24065)
(.stop 31 t24141 t24065)))))))
(.left true 532812500000000000000000000
(.right false 377500000000000000000000000
(.left false 375000000000000000000000000
(.right false 188750000000000000000000000
(.left true 309453125000000000000000000
(.stop 47 t24142 t24056)
(.stop 63 t24143 t24056))
(.left true 309453125000000000000000000
(.right false 283125000000000000000000000
(.stop 63 t24142 t24060)
(.stop 63 t24142 t24061))
(.right false 283125000000000000000000000
(.stop 63 t24143 t24060)
(.left true 402519531250000000000000000
(.stop 63 t24144 t24061)
(.stop 63 t24145 t24061)))))
(.right false 188750000000000000000000000
(.left true 309453125000000000000000000
(.stop 63 t24146 t24056)
(.left true 402519531250000000000000000
(.stop 63 t24147 t24056)
(.stop 63 t24148 t24056)))
(.right false 283125000000000000000000000
(.left true 309453125000000000000000000
(.stop 63 t24146 t24060)
(.left true 402519531250000000000000000
(.stop 63 t24147 t24060)
(.stop 63 t24148 t24060)))
(.left true 309453125000000000000000000
(.stop 63 t24146 t24061)
(.left true 402519531250000000000000000
(.stop 95 t24147 t24061)
(.stop 127 t24148 t24061))))))
(.right false 566250000000000000000000000
(.left false 375000000000000000000000000
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.stop 63 t24142 t24067)
(.stop 95 t24142 t24066))
(.right true 176250000000000000000000000
(.left true 402519531250000000000000000
(.stop 63 t24144 t24067)
(.stop 63 t24145 t24067))
(.left true 402519531250000000000000000
(.right false 471875000000000000000000000
(.stop 63 t24144 t24083)
(.stop 95 t24144 t24084))
(.left false 312500000000000000000000000
(.stop 63 t24149 t24066)
(.stop 95 t24150 t24066)))))
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t24146 t24067)
(.right false 471875000000000000000000000
(.stop 63 t24146 t24083)
(.stop 95 t24146 t24084)))
(.right true 176250000000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t24147 t24067)
(.left false 437500000000000000000000000
(.stop 63 t24151 t24067)
(.stop 95 t24152 t24067)))
(.left true 402519531250000000000000000
(.right false 471875000000000000000000000
(.stop 95 t24147 t24083)
(.stop 95 t24147 t24084))
(.right false 471875000000000000000000000
(.stop 95 t24148 t24083)
(.left false 437500000000000000000000000
(.stop 63 t24151 t24084)
(.stop 95 t24152 t24084)))))))
(.left false 375000000000000000000000000
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.stop 63 t24142 t24071)
(.stop 95 t24142 t24070))
(.right true 176250000000000000000000000
(.left true 402519531250000000000000000
(.stop 63 t24144 t24071)
(.stop 95 t24145 t24071))
(.left false 312500000000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t24153 t24070)
(.stop 95 t24149 t24070))
(.left true 402519531250000000000000000
(.stop 95 t24154 t24070)
(.stop 95 t24150 t24070)))))
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t24146 t24071)
(.left false 437500000000000000000000000
(.stop 95 t24155 t24070)
(.stop 95 t24156 t24070)))
(.right true 176250000000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t24147 t24071)
(.right true 102812500000000000000000000
(.stop 63 t24148 t24098)
(.stop 95 t24148 t24097)))
(.left true 402519531250000000000000000
(.left false 437500000000000000000000000
(.stop 95 t24157 t24070)
(.stop 95 t24158 t24070))
(.left false 437500000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t24151 t24159)
(.stop 95 t24151 t24160))
(.right false 660625000000000000000000000
(.stop 95 t24152 t24159)
(.stop 95 t24152 t24160)))))))))
(.right false 377500000000000000000000000
(.left true 905078125000000000000000000
(.left false 375000000000000000000000000
(.right false 188750000000000000000000000
(.stop 47 t24161 t24056)
(.left true 700332031250000000000000000
(.stop 63 t24162 t24057)
(.stop 47 t24163 t24057)))
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.stop 47 t24164 t24056)
(.stop 47 t24165 t24056))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.stop 63 t24164 t24060)
(.stop 63 t24164 t24061))
(.left false 437500000000000000000000000
(.stop 47 t24166 t24057)
(.stop 47 t24167 t24057)))))
(.left false 375000000000000000000000000
(.left true 1147050781250000000000000000
(.stop 47 t24168 t24126)
(.stop 31 t24169 t24126))
(.left true 1147050781250000000000000000
(.stop 47 t24170 t24126)
(.stop 31 t24171 t24126))))
(.left true 905078125000000000000000000
(.left false 375000000000000000000000000
(.right false 566250000000000000000000000
(.left true 700332031250000000000000000
(.left false 312500000000000000000000000
(.stop 63 t24172 t24063)
(.stop 95 t24173 t24063))
(.stop 63 t24163 t24063))
(.left true 700332031250000000000000000
(.left false 312500000000000000000000000
(.right true 176250000000000000000000000
(.stop 47 t24172 t24071)
(.stop 63 t24172 t24070))
(.right true 176250000000000000000000000
(.stop 47 t24173 t24071)
(.stop 95 t24173 t24070)))
(.left false 312500000000000000000000000
(.stop 47 t24174 t24065)
(.stop 95 t24175 t24065))))
(.right false 566250000000000000000000000
(.left true 700332031250000000000000000
(.right true 176250000000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t24176 t24067)
(.stop 63 t24177 t24067))
(.left false 437500000000000000000000000
(.stop 95 t24176 t24066)
(.right false 471875000000000000000000000
(.stop 63 t24177 t24083)
(.stop 63 t24177 t24084))))
(.left false 437500000000000000000000000
(.stop 63 t24166 t24063)
(.right false 471875000000000000000000000
(.stop 63 t24167 t24178)
(.stop 63 t24167 t24179))))
(.left true 700332031250000000000000000
(.right true 176250000000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t24176 t24071)
(.stop 95 t24177 t24071))
(.left false 437500000000000000000000000
(.right false 660625000000000000000000000
(.stop 63 t24176 t24159)
(.stop 95 t24176 t24160))
(.right false 660625000000000000000000000
(.stop 95 t24177 t24159)
(.stop 127 t24177 t24160))))
(.left false 437500000000000000000000000
(.right true 176250000000000000000000000
(.stop 47 t24166 t24071)
(.stop 95 t24166 t24070))
(.right true 176250000000000000000000000
(.stop 63 t24167 t24071)
(.left true 798051757812500000000000000
(.stop 95 t24180 t24070)
(.stop 63 t24181 t24070)))))))
(.left false 375000000000000000000000000
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.stop 47 t24168 t24063)
(.stop 31 t24169 t24063))
(.left true 1147050781250000000000000000
(.stop 47 t24168 t24065)
(.stop 31 t24169 t24065)))
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.stop 47 t24170 t24063)
(.stop 31 t24171 t24063))
(.left true 1147050781250000000000000000
(.left false 437500000000000000000000000
(.stop 47 t24182 t24065)
(.stop 47 t24183 t24065))
(.stop 47 t24171 t24065))))))))
(.left true 2915312500000000000000000000
(.left false 250000000000000000000000000
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.stop 31 t24184 t24126)
(.left false 125000000000000000000000000
(.stop 31 t24185 t24186)
(.stop 31 t24187 t24186)))
(.stop 31 t24188 t24189))
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.left false 375000000000000000000000000
(.stop 31 t24190 t24126)
(.stop 31 t24191 t24126))
(.left false 375000000000000000000000000
(.stop 31 t24190 t24186)
(.stop 47 t24191 t24186)))
(.left false 375000000000000000000000000
(.stop 23 t24192 t24189)
(.stop 23 t24193 t24189))))
(.left false 250000000000000000000000000
(.left true 3883203125000000000000000000
(.stop 23 t24194 t24189)
(.stop 15 t24195 t24189))
(.left true 3883203125000000000000000000
(.stop 23 t24196 t24189)
(.stop 15 t24197 t24189)))))
(.left true 1426250000000000000000000000
(.left false 750000000000000000000000000
(.left true 532812500000000000000000000
(.right false 377500000000000000000000000
(.right false 188750000000000000000000000
(.left false 625000000000000000000000000
(.left true 309453125000000000000000000
(.stop 63 t24198 t24056)
(.right false 94375000000000000000000000
(.stop 63 t24199 t24200)
(.left true 402519531250000000000000000
(.stop 63 t24201 t24202)
(.stop 63 t24203 t24202))))
(.left true 309453125000000000000000000
(.stop 63 t24204 t24056)
(.right false 94375000000000000000000000
(.left true 402519531250000000000000000
(.stop 63 t24205 t24200)
(.stop 63 t24206 t24200))
(.left true 402519531250000000000000000
(.stop 63 t24205 t24202)
(.stop 95 t24206 t24202)))))
(.left false 625000000000000000000000000
(.right false 283125000000000000000000000
(.left true 309453125000000000000000000
(.stop 63 t24198 t24060)
(.left true 402519531250000000000000000
(.stop 63 t24201 t24060)
(.stop 127 t24203 t24060)))
(.left true 309453125000000000000000000
(.stop 95 t24198 t24061)
(.right true 176250000000000000000000000
(.left true 402519531250000000000000000
(.stop 63 t24201 t24082)
(.stop 95 t24203 t24082))
(.left true 402519531250000000000000000
(.stop 95 t24201 t24081)
(.stop 95 t24203 t24081)))))
(.right false 283125000000000000000000000
(.left true 309453125000000000000000000
(.stop 63 t24204 t24060)
(.left true 402519531250000000000000000
(.stop 95 t24205 t24060)
(.right true 176250000000000000000000000
(.stop 95 t24206 t24208)
(.stop 95 t24206 t24207))))
(.left true 309453125000000000000000000
(.stop 95 t24204 t24061)
(.right true 176250000000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t24205 t24082)
(.stop 127 t24206 t24082))
(.left true 402519531250000000000000000
(.stop 95 t24205 t24081)
(.stop 159 t24206 t24081)))))))
(.right false 566250000000000000000000000
(.left false 625000000000000000000000000
(.right true 176250000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t24198 t24067)
(.right true 102812500000000000000000000
(.left true 402519531250000000000000000
(.stop 63 t24201 t24092)
(.stop 63 t24203 t24092))
(.left true 402519531250000000000000000
(.stop 95 t24201 t24091)
(.right false 471875000000000000000000000
(.stop 95 t24203 t24211)
(.stop 95 t24203 t24212)))))
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t24198 t24083)
(.stop 95 t24198 t24084))
(.right false 471875000000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t24201 t24083)
(.left false 562500000000000000000000000
(.stop 95 t24209 t24083)
(.stop 95 t24210 t24083)))
(.left true 402519531250000000000000000
(.stop 95 t24201 t24084)
(.left false 562500000000000000000000000
(.stop 95 t24209 t24084)
(.stop 95 t24210 t24084))))))
(.right true 176250000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t24204 t24067)
(.right true 102812500000000000000000000
(.left true 402519531250000000000000000
(.stop 63 t24205 t24092)
(.stop 95 t24206 t24092))
(.left true 402519531250000000000000000
(.stop 95 t24205 t24091)
(.right false 471875000000000000000000000
(.stop 95 t24206 t24211)
(.stop 95 t24206 t24212)))))
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t24204 t24083)
(.stop 95 t24204 t24084))
(.right false 471875000000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t24205 t24083)
(.left false 687500000000000000000000000
(.stop 95 t24213 t24083)
(.stop 95 t24214 t24083)))
(.left true 402519531250000000000000000
(.stop 95 t24205 t24084)
(.left false 687500000000000000000000000
(.stop 127 t24213 t24084)
(.stop 127 t24214 t24084)))))))
(.left false 625000000000000000000000000
(.right true 176250000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t24198 t24071)
(.right true 102812500000000000000000000
(.left true 402519531250000000000000000
(.stop 63 t24201 t24098)
(.stop 63 t24203 t24098))
(.left true 402519531250000000000000000
(.stop 95 t24201 t24097)
(.left false 562500000000000000000000000
(.stop 95 t24209 t24097)
(.stop 95 t24210 t24097)))))
(.left true 309453125000000000000000000
(.right true 220312500000000000000000000
(.stop 95 t24198 t24086)
(.stop 95 t24198 t24085))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.stop 95 t24201 t24159)
(.right true 220312500000000000000000000
(.stop 95 t24201 t24216)
(.stop 95 t24201 t24215)))
(.left false 562500000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t24209 t24159)
(.left true 463012695312500000000000000
(.stop 95 t24217 t24160)
(.stop 95 t24218 t24160)))
(.right false 660625000000000000000000000
(.stop 127 t24210 t24159)
(.right true 220312500000000000000000000
(.stop 95 t24210 t24216)
(.stop 127 t24210 t24215)))))))
(.right true 176250000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t24204 t24071)
(.right true 102812500000000000000000000
(.left true 402519531250000000000000000
(.stop 63 t24205 t24098)
(.stop 95 t24206 t24098))
(.left true 402519531250000000000000000
(.stop 95 t24205 t24097)
(.left false 687500000000000000000000000
(.stop 95 t24213 t24097)
(.stop 95 t24214 t24097)))))
(.left true 309453125000000000000000000
(.right true 220312500000000000000000000
(.stop 95 t24204 t24086)
(.stop 95 t24204 t24085))
(.left true 402519531250000000000000000
(.right true 220312500000000000000000000
(.stop 127 t24205 t24086)
(.right false 660625000000000000000000000
(.stop 95 t24205 t24219)
(.stop 95 t24205 t24215)))
(.right false 660625000000000000000000000
(.left false 687500000000000000000000000
(.right true 220312500000000000000000000
(.stop 95 t24213 t24220)
(.stop 127 t24213 t24219))
(.right true 220312500000000000000000000
(.stop 95 t24214 t24220)
(.stop 127 t24214 t24219)))
(.right true 220312500000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t24213 t24216)
(.stop 127 t24214 t24216))
(.left false 687500000000000000000000000
(.stop 127 t24213 t24215)
(.stop 127 t24214 t24215))))))))))
(.right false 377500000000000000000000000
(.left true 905078125000000000000000000
(.left false 625000000000000000000000000
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.stop 95 t24221 t24056)
(.stop 63 t24222 t24056))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.left false 562500000000000000000000000
(.stop 63 t24223 t24060)
(.stop 63 t24224 t24060))
(.left false 562500000000000000000000000
(.stop 63 t24223 t24061)
(.right true 176250000000000000000000000
(.stop 63 t24224 t24082)
(.stop 95 t24224 t24081))))
(.right false 283125000000000000000000000
(.left false 562500000000000000000000000
(.stop 47 t24225 t24060)
(.stop 63 t24226 t24060))
(.left false 562500000000000000000000000
(.stop 63 t24225 t24061)
(.stop 63 t24226 t24061)))))
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.right false 94375000000000000000000000
(.stop 95 t24227 t24200)
(.left false 687500000000000000000000000
(.stop 63 t24228 t24202)
(.stop 95 t24229 t24202)))
(.left false 687500000000000000000000000
(.stop 63 t24230 t24056)
(.right false 94375000000000000000000000
(.stop 63 t24231 t24200)
(.stop 63 t24231 t24202))))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t24228 t24060)
(.right true 176250000000000000000000000
(.stop 95 t24229 t24208)
(.stop 95 t24229 t24207)))
(.right true 176250000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t24228 t24082)
(.stop 159 t24229 t24082))
(.left false 687500000000000000000000000
(.stop 95 t24228 t24081)
(.left true 611918945312500000000000000
(.stop 95 t24232 t24081)
(.stop 95 t24233 t24081)))))
(.right false 283125000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t24230 t24060)
(.left true 798051757812500000000000000
(.stop 95 t24234 t24060)
(.stop 63 t24235 t24060)))
(.left false 687500000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t24236 t24061)
(.stop 63 t24237 t24061))
(.right true 176250000000000000000000000
(.stop 127 t24231 t24082)
(.left true 798051757812500000000000000
(.stop 95 t24234 t24081)
(.stop 63 t24235 t24081))))))))
(.left false 625000000000000000000000000
(.left true 1147050781250000000000000000
(.right false 188750000000000000000000000
(.stop 47 t24238 t24056)
(.left false 562500000000000000000000000
(.stop 47 t24239 t24057)
(.stop 47 t24240 t24057)))
(.stop 47 t24241 t24126))
(.left true 1147050781250000000000000000
(.right false 188750000000000000000000000
(.left false 687500000000000000000000000
(.stop 47 t24242 t24056)
(.stop 63 t24243 t24056))
(.left false 687500000000000000000000000
(.stop 95 t24242 t24057)
(.right false 283125000000000000000000000
(.stop 63 t24243 t24060)
(.stop 95 t24243 t24061))))
(.right false 188750000000000000000000000
(.stop 47 t24244 t24056)
(.stop 47 t24244 t24057)))))
(.left true 905078125000000000000000000
(.left false 625000000000000000000000000
(.right false 566250000000000000000000000
(.left true 700332031250000000000000000
(.right true 176250000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t24223 t24067)
(.right true 102812500000000000000000000
(.stop 63 t24224 t24092)
(.stop 95 t24224 t24091)))
(.right false 471875000000000000000000000
(.left false 562500000000000000000000000
(.stop 63 t24223 t24083)
(.stop 95 t24224 t24083))
(.left false 562500000000000000000000000
(.stop 95 t24223 t24084)
(.left true 611918945312500000000000000
(.stop 95 t24245 t24084)
(.stop 95 t24246 t24084)))))
(.left false 562500000000000000000000000
(.right true 176250000000000000000000000
(.stop 63 t24225 t24067)
(.right false 471875000000000000000000000
(.stop 63 t24225 t24083)
(.stop 63 t24225 t24084)))
(.right true 176250000000000000000000000
(.left true 798051757812500000000000000
(.stop 63 t24247 t24067)
(.stop 63 t24248 t24067))
(.right false 471875000000000000000000000
(.stop 95 t24226 t24083)
(.stop 127 t24226 t24084)))))
(.left true 700332031250000000000000000
(.right true 176250000000000000000000000
(.left false 562500000000000000000000000
(.right true 102812500000000000000000000
(.stop 63 t24223 t24098)
(.stop 95 t24223 t24097))
(.right true 102812500000000000000000000
(.stop 63 t24224 t24098)
(.stop 127 t24224 t24097)))
(.left false 562500000000000000000000000
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t24249 t24159)
(.stop 95 t24250 t24159))
(.left true 611918945312500000000000000
(.stop 95 t24249 t24160)
(.stop 95 t24250 t24160)))
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t24245 t24159)
(.stop 95 t24246 t24159))
(.left true 611918945312500000000000000
(.stop 127 t24245 t24160)
(.stop 127 t24246 t24160)))))
(.right true 176250000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t24225 t24071)
(.left true 798051757812500000000000000
(.stop 95 t24247 t24071)
(.stop 63 t24248 t24071)))
(.left false 562500000000000000000000000
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.stop 63 t24251 t24159)
(.stop 95 t24251 t24160))
(.stop 95 t24252 t24070))
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.stop 95 t24247 t24159)
(.stop 95 t24247 t24160))
(.right false 660625000000000000000000000
(.stop 63 t24248 t24159)
(.stop 95 t24248 t24160)))))))
(.right false 566250000000000000000000000
(.left true 700332031250000000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t24228 t24092)
(.stop 95 t24229 t24092))
(.right false 471875000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t24228 t24211)
(.stop 95 t24229 t24211))
(.left false 687500000000000000000000000
(.stop 95 t24228 t24212)
(.stop 95 t24229 t24212))))
(.right false 471875000000000000000000000
(.left false 687500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t24253 t24083)
(.stop 95 t24254 t24083))
(.left true 611918945312500000000000000
(.stop 95 t24232 t24083)
(.stop 95 t24233 t24083)))
(.left false 687500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t24253 t24084)
(.stop 95 t24254 t24084))
(.left true 611918945312500000000000000
(.stop 95 t24232 t24084)
(.stop 127 t24233 t24084)))))
(.right true 176250000000000000000000000
(.left false 687500000000000000000000000
(.left true 798051757812500000000000000
(.right false 471875000000000000000000000
(.stop 63 t24236 t24255)
(.stop 63 t24236 t24256))
(.stop 95 t24237 t24067))
(.left true 798051757812500000000000000
(.right false 471875000000000000000000000
(.stop 95 t24234 t24255)
(.stop 95 t24234 t24256))
(.right false 471875000000000000000000000
(.stop 63 t24235 t24255)
(.stop 95 t24235 t24256))))
(.right false 471875000000000000000000000
(.left false 687500000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t24236 t24083)
(.stop 63 t24237 t24083))
(.left true 798051757812500000000000000
(.stop 95 t24234 t24083)
(.stop 95 t24235 t24083)))
(.left false 687500000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t24236 t24084)
(.stop 63 t24237 t24084))
(.left true 798051757812500000000000000
(.stop 95 t24234 t24084)
(.stop 95 t24235 t24084))))))
(.left true 700332031250000000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t24228 t24098)
(.stop 95 t24229 t24098))
(.left false 687500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t24253 t24097)
(.stop 95 t24254 t24097))
(.right false 660625000000000000000000000
(.stop 127 t24229 t24257)
(.stop 159 t24229 t24258))))
(.left false 687500000000000000000000000
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t24253 t24159)
(.stop 127 t24254 t24159))
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 95 t24253 t24216)
(.stop 127 t24253 t24215))
(.right true 220312500000000000000000000
(.stop 127 t24254 t24216)
(.stop 159 t24254 t24215))))
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t24232 t24159)
(.right true 220312500000000000000000000
(.stop 127 t24233 t24220)
(.stop 127 t24233 t24219)))
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 95 t24232 t24216)
(.stop 127 t24232 t24215))
(.right true 220312500000000000000000000
(.stop 127 t24233 t24216)
(.stop 159 t24233 t24215))))))
(.right true 176250000000000000000000000
(.left false 687500000000000000000000000
(.left true 798051757812500000000000000
(.right true 102812500000000000000000000
(.stop 63 t24236 t24098)
(.stop 95 t24236 t24097))
(.stop 127 t24237 t24071))
(.right true 102812500000000000000000000
(.stop 95 t24231 t24098)
(.left true 798051757812500000000000000
(.stop 127 t24234 t24097)
(.stop 95 t24235 t24097))))
(.left false 687500000000000000000000000
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.stop 95 t24236 t24159)
(.right true 220312500000000000000000000
(.stop 95 t24236 t24216)
(.stop 127 t24236 t24215)))
(.right false 660625000000000000000000000
(.stop 95 t24237 t24159)
(.stop 127 t24237 t24160)))
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.right true 220312500000000000000000000
(.stop 95 t24234 t24220)
(.stop 127 t24234 t24219))
(.right true 220312500000000000000000000
(.stop 127 t24234 t24216)
(.stop 159 t24234 t24215)))
(.right false 660625000000000000000000000
(.stop 127 t24235 t24159)
(.right true 220312500000000000000000000
(.stop 95 t24235 t24216)
(.stop 127 t24235 t24215)))))))))
(.left false 625000000000000000000000000
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.left false 562500000000000000000000000
(.stop 47 t24239 t24063)
(.left true 1021411132812500000000000000
(.stop 63 t24259 t24063)
(.stop 47 t24260 t24063)))
(.stop 47 t24241 t24063))
(.left true 1147050781250000000000000000
(.left false 562500000000000000000000000
(.left true 1021411132812500000000000000
(.stop 63 t24261 t24065)
(.stop 47 t24262 t24065))
(.left true 1021411132812500000000000000
(.right true 176250000000000000000000000
(.stop 47 t24259 t24071)
(.stop 63 t24259 t24070))
(.stop 47 t24260 t24065)))
(.stop 47 t24241 t24065)))
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.left false 687500000000000000000000000
(.left true 1021411132812500000000000000
(.right true 176250000000000000000000000
(.stop 47 t24263 t24067)
(.stop 63 t24263 t24066))
(.stop 47 t24264 t24063))
(.right true 176250000000000000000000000
(.left true 1021411132812500000000000000
(.stop 63 t24265 t24067)
(.stop 47 t24266 t24067))
(.left true 1021411132812500000000000000
(.stop 127 t24265 t24066)
(.stop 47 t24266 t24066))))
(.stop 63 t24244 t24063))
(.left true 1147050781250000000000000000
(.left false 687500000000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t24242 t24071)
(.left true 1021411132812500000000000000
(.stop 95 t24263 t24070)
(.stop 47 t24264 t24070)))
(.right true 176250000000000000000000000
(.left true 1021411132812500000000000000
(.stop 95 t24265 t24071)
(.stop 47 t24266 t24071))
(.left true 1021411132812500000000000000
(.right false 660625000000000000000000000
(.stop 63 t24265 t24159)
(.stop 95 t24265 t24160))
(.stop 63 t24266 t24070))))
(.left false 687500000000000000000000000
(.stop 47 t24267 t24065)
(.stop 47 t24268 t24065))))))))
(.right false 377500000000000000000000000
(.left true 532812500000000000000000000
(.right false 188750000000000000000000000
(.left false 875000000000000000000000000
(.left true 309453125000000000000000000
(.stop 63 t24269 t24056)
(.right false 94375000000000000000000000
(.left true 402519531250000000000000000
(.stop 63 t24270 t24200)
(.stop 95 t24271 t24200))
(.left true 402519531250000000000000000
(.stop 63 t24270 t24202)
(.left false 812500000000000000000000000
(.stop 95 t24272 t24202)
(.stop 95 t24273 t24202)))))
(.right false 94375000000000000000000000
(.left true 309453125000000000000000000
(.stop 63 t24274 t24200)
(.left true 402519531250000000000000000
(.stop 63 t24275 t24200)
(.left false 937500000000000000000000000
(.stop 63 t24276 t24200)
(.stop 95 t24277 t24200))))
(.left true 309453125000000000000000000
(.stop 63 t24274 t24202)
(.left true 402519531250000000000000000
(.stop 63 t24275 t24202)
(.left false 937500000000000000000000000
(.stop 95 t24276 t24202)
(.stop 127 t24277 t24202))))))
(.left false 875000000000000000000000000
(.right false 283125000000000000000000000
(.left true 309453125000000000000000000
(.stop 63 t24269 t24060)
(.right true 176250000000000000000000000
(.left true 402519531250000000000000000
(.stop 63 t24270 t24208)
(.left false 812500000000000000000000000
(.stop 95 t24272 t24208)
(.stop 95 t24273 t24208)))
(.left true 402519531250000000000000000
(.stop 95 t24270 t24207)
(.left false 812500000000000000000000000
(.stop 95 t24272 t24207)
(.stop 95 t24273 t24207)))))
(.right true 176250000000000000000000000
(.left true 309453125000000000000000000
(.stop 63 t24269 t24082)
(.left true 402519531250000000000000000
(.stop 95 t24270 t24082)
(.right true 102812500000000000000000000
(.stop 95 t24271 t24279)
(.stop 95 t24271 t24278))))
(.left true 309453125000000000000000000
(.stop 95 t24269 t24081)
(.left true 402519531250000000000000000
(.stop 95 t24270 t24081)
(.left false 812500000000000000000000000
(.stop 95 t24272 t24081)
(.stop 95 t24273 t24081))))))
(.right false 283125000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t24274 t24060)
(.right true 176250000000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t24275 t24208)
(.left false 937500000000000000000000000
(.stop 95 t24276 t24208)
(.stop 95 t24277 t24208)))
(.left true 402519531250000000000000000
(.stop 95 t24275 t24207)
(.left false 937500000000000000000000000
(.stop 95 t24276 t24207)
(.stop 95 t24277 t24207)))))
(.right true 176250000000000000000000000
(.left true 309453125000000000000000000
(.stop 63 t24274 t24082)
(.left true 402519531250000000000000000
(.stop 95 t24275 t24082)
(.right true 102812500000000000000000000
(.stop 95 t24280 t24279)
(.stop 127 t24280 t24278))))
(.left true 309453125000000000000000000
(.stop 95 t24274 t24081)
(.left true 402519531250000000000000000
(.stop 95 t24275 t24081)
(.left false 937500000000000000000000000
(.stop 127 t24276 t24081)
(.stop 127 t24277 t24081))))))))
(.left true 905078125000000000000000000
(.left false 875000000000000000000000000
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.right false 94375000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t24281 t24200)
(.left true 611918945312500000000000000
(.stop 63 t24282 t24200)
(.stop 95 t24283 t24200)))
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t24284 t24202)
(.stop 95 t24285 t24202))
(.left true 611918945312500000000000000
(.stop 95 t24282 t24202)
(.right true 176250000000000000000000000
(.stop 95 t24283 t24287)
(.stop 95 t24283 t24286)))))
(.left false 812500000000000000000000000
(.right false 94375000000000000000000000
(.stop 95 t24288 t24200)
(.left true 798051757812500000000000000
(.stop 63 t24289 t24202)
(.stop 63 t24290 t24202)))
(.right false 94375000000000000000000000
(.left true 798051757812500000000000000
(.stop 63 t24291 t24200)
(.stop 63 t24292 t24200))
(.left true 798051757812500000000000000
(.right false 141562500000000000000000000
(.stop 95 t24291 t24293)
(.stop 95 t24291 t24294))
(.left false 843750000000000000000000000
(.stop 63 t24295 t24202)
(.stop 95 t24296 t24202))))))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.left false 812500000000000000000000000
(.right true 176250000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t24284 t24208)
(.stop 95 t24285 t24208))
(.left true 611918945312500000000000000
(.stop 95 t24284 t24207)
(.stop 95 t24285 t24207)))
(.right true 176250000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t24282 t24208)
(.right true 102812500000000000000000000
(.stop 95 t24283 t24300)
(.stop 95 t24283 t24299)))
(.left true 611918945312500000000000000
(.stop 95 t24282 t24207)
(.right false 235937500000000000000000000
(.stop 95 t24283 t24297)
(.stop 95 t24283 t24298)))))
(.right true 176250000000000000000000000
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t24281 t24279)
(.stop 127 t24281 t24278))
(.right true 102812500000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t24282 t24279)
(.stop 95 t24283 t24279))
(.left true 611918945312500000000000000
(.stop 95 t24282 t24278)
(.stop 95 t24283 t24278))))
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t24284 t24081)
(.stop 95 t24285 t24081))
(.left true 611918945312500000000000000
(.stop 95 t24282 t24081)
(.right false 330312500000000000000000000
(.stop 95 t24283 t24301)
(.stop 95 t24283 t24302))))))
(.right false 283125000000000000000000000
(.left false 812500000000000000000000000
(.left true 798051757812500000000000000
(.right true 176250000000000000000000000
(.stop 95 t24289 t24208)
(.stop 95 t24289 t24207))
(.stop 95 t24290 t24060))
(.left true 798051757812500000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t24291 t24300)
(.stop 95 t24291 t24299))
(.stop 191 t24291 t24207))
(.right true 176250000000000000000000000
(.stop 127 t24292 t24208)
(.stop 127 t24292 t24207))))
(.left false 812500000000000000000000000
(.right true 176250000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t24289 t24082)
(.stop 95 t24290 t24082))
(.left true 798051757812500000000000000
(.stop 95 t24289 t24081)
(.stop 95 t24290 t24081)))
(.right true 176250000000000000000000000
(.left true 798051757812500000000000000
(.right true 102812500000000000000000000
(.stop 95 t24291 t24279)
(.stop 95 t24291 t24278))
(.right true 102812500000000000000000000
(.stop 95 t24292 t24279)
(.stop 95 t24292 t24278)))
(.left true 798051757812500000000000000
(.right false 330312500000000000000000000
(.stop 95 t24291 t24301)
(.stop 95 t24291 t24302))
(.right false 330312500000000000000000000
(.stop 95 t24292 t24301)
(.stop 95 t24292 t24302))))))))
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.right false 94375000000000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t24303 t24200)
(.right false 47187500000000000000000000
(.stop 95 t24304 t24305)
(.stop 95 t24304 t24306)))
(.left true 611918945312500000000000000
(.stop 95 t24307 t24200)
(.right false 47187500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t24308 t24305)
(.stop 95 t24309 t24305))
(.left false 968750000000000000000000000
(.stop 95 t24308 t24306)
(.left true 654962158203125000000000000
(.stop 95 t24310 t24306)
(.stop 95 t24311 t24306))))))
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right true 176250000000000000000000000
(.stop 95 t24303 t24287)
(.stop 95 t24303 t24286))
(.right true 176250000000000000000000000
(.right false 141562500000000000000000000
(.stop 95 t24304 t24314)
(.stop 95 t24304 t24315))
(.right false 141562500000000000000000000
(.stop 95 t24304 t24312)
(.stop 95 t24304 t24313))))
(.left true 611918945312500000000000000
(.right true 176250000000000000000000000
(.stop 95 t24307 t24287)
(.stop 95 t24307 t24286))
(.right true 176250000000000000000000000
(.right false 141562500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t24308 t24314)
(.stop 127 t24309 t24314))
(.left false 968750000000000000000000000
(.stop 95 t24308 t24315)
(.right true 102812500000000000000000000
(.stop 95 t24309 t24317)
(.stop 95 t24309 t24316))))
(.right false 141562500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t24308 t24312)
(.stop 95 t24309 t24312))
(.left false 968750000000000000000000000
(.stop 95 t24308 t24313)
(.stop 127 t24309 t24313)))))))
(.left false 937500000000000000000000000
(.right false 94375000000000000000000000
(.left true 798051757812500000000000000
(.left false 906250000000000000000000000
(.stop 95 t24318 t24200)
(.right false 47187500000000000000000000
(.stop 95 t24319 t24305)
(.stop 95 t24319 t24306)))
(.left false 906250000000000000000000000
(.stop 95 t24320 t24200)
(.left true 850401611328125000000000000
(.stop 95 t24321 t24200)
(.stop 95 t24322 t24200))))
(.left true 798051757812500000000000000
(.right true 176250000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t24318 t24287)
(.right false 141562500000000000000000000
(.stop 95 t24319 t24314)
(.stop 95 t24319 t24315)))
(.right false 141562500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t24318 t24312)
(.stop 95 t24319 t24312))
(.left false 906250000000000000000000000
(.stop 95 t24318 t24313)
(.stop 95 t24319 t24313))))
(.left false 906250000000000000000000000
(.right false 141562500000000000000000000
(.stop 95 t24320 t24293)
(.stop 95 t24320 t24294))
(.right false 141562500000000000000000000
(.stop 95 t24323 t24293)
(.right true 176250000000000000000000000
(.stop 95 t24323 t24315)
(.stop 95 t24323 t24313))))))
(.right false 94375000000000000000000000
(.left true 798051757812500000000000000
(.left false 968750000000000000000000000
(.right false 47187500000000000000000000
(.left true 748028564453125000000000000
(.stop 95 t24324 t24305)
(.stop 95 t24325 t24305))
(.left true 748028564453125000000000000
(.stop 95 t24324 t24306)
(.stop 95 t24325 t24306)))
(.right false 47187500000000000000000000
(.left true 748028564453125000000000000
(.stop 95 t24326 t24305)
(.left false 984375000000000000000000000
(.stop 95 t24327 t24305)
(.left true 772749328613281250000000000
(.stop 95 t24328 t24305)
(.stop 95 t24329 t24305))))
(.left true 748028564453125000000000000
(.right true 176250000000000000000000000
(.stop 127 t24326 t24331)
(.stop 127 t24326 t24330))
(.right true 176250000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t24327 t24331)
(.left true 772749328613281250000000000
(.stop 95 t24328 t24331)
(.stop 127 t24329 t24331)))
(.left false 984375000000000000000000000
(.stop 95 t24327 t24330)
(.right false 70781250000000000000000000
(.stop 95 t24332 t24333)
(.stop 127 t24332 t24334)))))))
(.left false 968750000000000000000000000
(.left true 850401611328125000000000000
(.right false 47187500000000000000000000
(.stop 95 t24335 t24305)
(.stop 95 t24335 t24306))
(.right false 47187500000000000000000000
(.stop 95 t24336 t24305)
(.stop 95 t24336 t24306)))
(.left true 850401611328125000000000000
(.right false 47187500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t24337 t24305)
(.left true 823935852050781250000000000
(.stop 95 t24338 t24305)
(.stop 95 t24339 t24305)))
(.left false 984375000000000000000000000
(.stop 95 t24337 t24306)
(.right true 176250000000000000000000000
(.left true 823935852050781250000000000
(.stop 95 t24338 t24331)
(.stop 95 t24339 t24331))
(.left true 823935852050781250000000000
(.stop 95 t24338 t24330)
(.stop 95 t24339 t24330)))))
(.right false 47187500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t24340 t24305)
(.left true 877449035644531250000000000
(.stop 95 t24341 t24305)
(.stop 95 t24342 t24305)))
(.left false 984375000000000000000000000
(.stop 95 t24340 t24306)
(.left true 877449035644531250000000000
(.right true 176250000000000000000000000
(.stop 95 t24341 t24331)
(.stop 95 t24341 t24330))
(.stop 95 t24342 t24306)))))))
(.left true 798051757812500000000000000
(.right true 176250000000000000000000000
(.left false 968750000000000000000000000
(.right false 141562500000000000000000000
(.left true 748028564453125000000000000
(.stop 95 t24324 t24314)
(.stop 95 t24325 t24314))
(.left true 748028564453125000000000000
(.stop 95 t24324 t24315)
(.stop 95 t24325 t24315)))
(.right false 141562500000000000000000000
(.left true 748028564453125000000000000
(.right true 102812500000000000000000000
(.stop 95 t24326 t24349)
(.stop 95 t24326 t24348))
(.right true 102812500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t24327 t24349)
(.stop 127 t24332 t24349))
(.left false 984375000000000000000000000
(.stop 95 t24327 t24348)
(.left true 772749328613281250000000000
(.stop 95 t24328 t24348)
(.stop 95 t24329 t24348)))))
(.left true 748028564453125000000000000
(.right true 102812500000000000000000000
(.stop 95 t24326 t24317)
(.stop 95 t24326 t24316))
(.right true 102812500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t24327 t24317)
(.stop 127 t24332 t24317))
(.left false 984375000000000000000000000
(.stop 95 t24327 t24316)
(.left true 772749328613281250000000000
(.stop 95 t24328 t24316)
(.stop 95 t24329 t24316)))))))
(.right false 141562500000000000000000000
(.left false 968750000000000000000000000
(.left true 748028564453125000000000000
(.stop 95 t24324 t24312)
(.stop 95 t24325 t24312))
(.left true 748028564453125000000000000
(.right false 117968750000000000000000000
(.stop 95 t24326 t24343)
(.stop 95 t24326 t24344))
(.right false 117968750000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t24327 t24343)
(.stop 127 t24332 t24343))
(.left false 984375000000000000000000000
(.stop 95 t24327 t24344)
(.stop 127 t24332 t24344)))))
(.left false 968750000000000000000000000
(.left true 748028564453125000000000000
(.stop 95 t24324 t24313)
(.stop 95 t24325 t24313))
(.left true 748028564453125000000000000
(.stop 127 t24326 t24313)
(.right false 165156250000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t24327 t24345)
(.stop 127 t24332 t24345))
(.stop 127 t24346 t24347))))))
(.left false 968750000000000000000000000
(.right false 141562500000000000000000000
(.left true 850401611328125000000000000
(.right true 176250000000000000000000000
(.stop 95 t24335 t24314)
(.stop 95 t24335 t24312))
(.stop 95 t24336 t24293))
(.right true 176250000000000000000000000
(.left true 850401611328125000000000000
(.stop 95 t24335 t24315)
(.stop 95 t24336 t24315))
(.left true 850401611328125000000000000
(.stop 95 t24335 t24313)
(.stop 95 t24336 t24313))))
(.right false 141562500000000000000000000
(.left true 850401611328125000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t24337 t24349)
(.stop 127 t24350 t24349))
(.left false 984375000000000000000000000
(.stop 95 t24337 t24348)
(.left true 823935852050781250000000000
(.stop 95 t24338 t24348)
(.stop 95 t24339 t24348))))
(.left false 984375000000000000000000000
(.stop 95 t24337 t24312)
(.right false 117968750000000000000000000
(.stop 127 t24350 t24343)
(.stop 127 t24350 t24344))))
(.right true 176250000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t24340 t24314)
(.right true 102812500000000000000000000
(.stop 95 t24351 t24349)
(.stop 127 t24351 t24348)))
(.left false 984375000000000000000000000
(.stop 95 t24340 t24312)
(.left true 877449035644531250000000000
(.stop 95 t24341 t24312)
(.stop 95 t24342 t24312)))))
(.right true 176250000000000000000000000
(.left true 850401611328125000000000000
(.right true 102812500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t24337 t24317)
(.stop 127 t24350 t24317))
(.left false 984375000000000000000000000
(.stop 95 t24337 t24316)
(.stop 191 t24350 t24316)))
(.right true 102812500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t24340 t24317)
(.stop 95 t24351 t24317))
(.left false 984375000000000000000000000
(.stop 95 t24340 t24316)
(.stop 127 t24351 t24316))))
(.left true 850401611328125000000000000
(.left false 984375000000000000000000000
(.stop 95 t24337 t24313)
(.right false 165156250000000000000000000
(.stop 95 t24350 t24345)
(.stop 95 t24350 t24347)))
(.left false 984375000000000000000000000
(.stop 95 t24340 t24313)
(.stop 127 t24351 t24313))))))))))
(.right false 283125000000000000000000000
(.left true 700332031250000000000000000
(.right true 176250000000000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t24303 t24208)
(.right true 102812500000000000000000000
(.stop 95 t24304 t24300)
(.right false 235937500000000000000000000
(.stop 95 t24304 t24352)
(.stop 95 t24304 t24353))))
(.left true 611918945312500000000000000
(.right true 102812500000000000000000000
(.stop 95 t24307 t24300)
(.stop 95 t24307 t24299))
(.right true 102812500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t24308 t24300)
(.left true 654962158203125000000000000
(.stop 95 t24310 t24300)
(.stop 95 t24311 t24300)))
(.right false 235937500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t24308 t24352)
(.stop 95 t24309 t24352))
(.left false 968750000000000000000000000
(.stop 95 t24308 t24353)
(.stop 95 t24309 t24353))))))
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t24303 t24207)
(.right false 235937500000000000000000000
(.stop 95 t24304 t24297)
(.stop 127 t24304 t24298)))
(.right false 235937500000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t24307 t24297)
(.left false 968750000000000000000000000
(.stop 95 t24308 t24297)
(.stop 127 t24309 t24297)))
(.left true 611918945312500000000000000
(.stop 95 t24307 t24298)
(.left false 968750000000000000000000000
(.stop 127 t24308 t24298)
(.stop 127 t24309 t24298))))))
(.left false 937500000000000000000000000
(.left true 798051757812500000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t24318 t24300)
(.stop 95 t24319 t24300))
(.left false 906250000000000000000000000
(.stop 95 t24318 t24299)
(.right false 235937500000000000000000000
(.stop 95 t24319 t24352)
(.stop 95 t24319 t24353))))
(.right false 235937500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t24318 t24297)
(.stop 95 t24319 t24297))
(.left false 906250000000000000000000000
(.stop 95 t24318 t24298)
(.stop 127 t24319 t24298))))
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t24320 t24300)
(.stop 95 t24323 t24300))
(.left false 906250000000000000000000000
(.stop 95 t24320 t24299)
(.left true 850401611328125000000000000
(.stop 95 t24321 t24299)
(.stop 95 t24322 t24299))))
(.right false 235937500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t24320 t24297)
(.stop 95 t24323 t24297))
(.left false 906250000000000000000000000
(.stop 95 t24320 t24298)
(.stop 95 t24323 t24298)))))
(.right true 176250000000000000000000000
(.left true 798051757812500000000000000
(.right true 102812500000000000000000000
(.left false 968750000000000000000000000
(.left true 748028564453125000000000000
(.stop 95 t24324 t24300)
(.stop 95 t24325 t24300))
(.left true 748028564453125000000000000
(.right false 235937500000000000000000000
(.stop 95 t24326 t24363)
(.stop 127 t24326 t24364))
(.right false 235937500000000000000000000
(.right true 55078125000000000000000000
(.stop 127 t24346 t24366)
(.stop 127 t24346 t24365))
(.right true 55078125000000000000000000
(.stop 127 t24346 t24368)
(.stop 127 t24346 t24367)))))
(.left false 968750000000000000000000000
(.right false 235937500000000000000000000
(.stop 127 t24360 t24352)
(.stop 159 t24360 t24353))
(.right false 235937500000000000000000000
(.left true 748028564453125000000000000
(.stop 127 t24326 t24352)
(.left false 984375000000000000000000000
(.stop 95 t24327 t24352)
(.stop 127 t24332 t24352)))
(.left true 748028564453125000000000000
(.stop 127 t24326 t24353)
(.right true 143203125000000000000000000
(.stop 127 t24346 t24362)
(.stop 127 t24346 t24361))))))
(.right true 102812500000000000000000000
(.left false 968750000000000000000000000
(.left true 850401611328125000000000000
(.stop 95 t24335 t24300)
(.stop 95 t24336 t24300))
(.left true 850401611328125000000000000
(.right false 235937500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t24337 t24363)
(.right true 55078125000000000000000000
(.stop 95 t24350 t24366)
(.stop 95 t24350 t24365)))
(.right true 55078125000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t24337 t24368)
(.stop 95 t24350 t24368))
(.stop 127 t24358 t24367)))
(.right false 235937500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t24340 t24363)
(.stop 95 t24351 t24363))
(.right true 55078125000000000000000000
(.stop 127 t24359 t24368)
(.stop 127 t24359 t24367)))))
(.left false 968750000000000000000000000
(.left true 850401611328125000000000000
(.right false 235937500000000000000000000
(.stop 95 t24335 t24352)
(.stop 95 t24335 t24353))
(.stop 127 t24336 t24299))
(.left true 850401611328125000000000000
(.right false 235937500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t24337 t24352)
(.stop 127 t24350 t24352))
(.left false 984375000000000000000000000
(.stop 95 t24337 t24353)
(.stop 127 t24350 t24353)))
(.right false 235937500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t24340 t24352)
(.stop 127 t24351 t24352))
(.left false 984375000000000000000000000
(.stop 95 t24340 t24353)
(.stop 127 t24351 t24353)))))))
(.left true 798051757812500000000000000
(.right false 235937500000000000000000000
(.left false 968750000000000000000000000
(.left true 748028564453125000000000000
(.stop 95 t24324 t24297)
(.stop 95 t24325 t24297))
(.left true 748028564453125000000000000
(.stop 127 t24326 t24297)
(.right false 212343750000000000000000000
(.stop 127 t24346 t24354)
(.stop 127 t24346 t24355))))
(.left false 968750000000000000000000000
(.left true 748028564453125000000000000
(.stop 95 t24324 t24298)
(.stop 127 t24325 t24298))
(.left true 748028564453125000000000000
(.stop 127 t24326 t24298)
(.right true 220312500000000000000000000
(.stop 127 t24346 t24357)
(.stop 127 t24346 t24356)))))
(.right false 235937500000000000000000000
(.left false 968750000000000000000000000
(.left true 850401611328125000000000000
(.stop 95 t24335 t24297)
(.stop 95 t24336 t24297))
(.left true 850401611328125000000000000
(.left false 984375000000000000000000000
(.stop 127 t24337 t24297)
(.stop 159 t24350 t24297))
(.left false 984375000000000000000000000
(.stop 95 t24340 t24297)
(.stop 127 t24351 t24297))))
(.left false 968750000000000000000000000
(.left true 850401611328125000000000000
(.stop 95 t24335 t24298)
(.stop 95 t24336 t24298))
(.left true 850401611328125000000000000
(.right true 220312500000000000000000000
(.stop 127 t24358 t24357)
(.stop 127 t24358 t24356))
(.stop 159 t24359 t24298))))))))
(.left true 700332031250000000000000000
(.right true 176250000000000000000000000
(.left false 937500000000000000000000000
(.right true 102812500000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t24303 t24279)
(.stop 95 t24304 t24279))
(.left true 611918945312500000000000000
(.stop 95 t24303 t24278)
(.stop 255 t24304 t24278)))
(.right true 102812500000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t24307 t24279)
(.left false 968750000000000000000000000
(.stop 95 t24308 t24279)
(.right true 55078125000000000000000000
(.stop 95 t24309 t24375)
(.stop 95 t24309 t24374))))
(.left true 611918945312500000000000000
(.stop 95 t24307 t24278)
(.left false 968750000000000000000000000
(.stop 127 t24308 t24278)
(.right false 330312500000000000000000000
(.stop 127 t24309 t24372)
(.stop 127 t24309 t24373))))))
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t24303 t24081)
(.right false 330312500000000000000000000
(.stop 127 t24304 t24301)
(.stop 127 t24304 t24302)))
(.left true 611918945312500000000000000
(.stop 159 t24307 t24081)
(.right false 330312500000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t24308 t24301)
(.stop 127 t24309 t24301))
(.right true 220312500000000000000000000
(.stop 127 t24369 t24371)
(.stop 127 t24369 t24370))))))
(.right true 176250000000000000000000000
(.left false 937500000000000000000000000
(.left true 798051757812500000000000000
(.right true 102812500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t24318 t24279)
(.stop 95 t24319 t24279))
(.left false 906250000000000000000000000
(.stop 95 t24318 t24278)
(.stop 127 t24319 t24278)))
(.right true 102812500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t24320 t24279)
(.stop 95 t24323 t24279))
(.left false 906250000000000000000000000
(.stop 95 t24320 t24278)
(.stop 127 t24323 t24278))))
(.left true 798051757812500000000000000
(.right true 102812500000000000000000000
(.left false 968750000000000000000000000
(.left true 748028564453125000000000000
(.stop 95 t24324 t24279)
(.stop 95 t24325 t24279))
(.left true 748028564453125000000000000
(.right true 55078125000000000000000000
(.stop 95 t24326 t24375)
(.stop 127 t24326 t24374))
(.right true 55078125000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t24327 t24375)
(.left true 772749328613281250000000000
(.stop 95 t24328 t24375)
(.stop 95 t24329 t24375)))
(.right false 330312500000000000000000000
(.stop 127 t24346 t24381)
(.stop 127 t24346 t24382)))))
(.left false 968750000000000000000000000
(.right false 330312500000000000000000000
(.stop 159 t24360 t24372)
(.stop 159 t24360 t24373))
(.right false 330312500000000000000000000
(.left true 748028564453125000000000000
(.stop 127 t24326 t24372)
(.right true 143203125000000000000000000
(.stop 127 t24346 t24378)
(.stop 127 t24346 t24377)))
(.left true 748028564453125000000000000
(.stop 127 t24326 t24373)
(.right true 143203125000000000000000000
(.stop 95 t24346 t24380)
(.stop 95 t24346 t24379))))))
(.right true 102812500000000000000000000
(.left false 968750000000000000000000000
(.left true 850401611328125000000000000
(.stop 95 t24335 t24279)
(.stop 95 t24336 t24279))
(.left true 850401611328125000000000000
(.right true 55078125000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t24337 t24375)
(.left true 823935852050781250000000000
(.stop 95 t24338 t24375)
(.stop 95 t24339 t24375)))
(.right false 330312500000000000000000000
(.stop 127 t24358 t24381)
(.stop 127 t24358 t24382)))
(.right true 55078125000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t24340 t24375)
(.stop 95 t24351 t24375))
(.right false 330312500000000000000000000
(.stop 95 t24359 t24381)
(.stop 95 t24359 t24382)))))
(.left false 968750000000000000000000000
(.left true 850401611328125000000000000
(.right false 330312500000000000000000000
(.stop 95 t24335 t24372)
(.stop 95 t24335 t24373))
(.stop 127 t24336 t24278))
(.left true 850401611328125000000000000
(.right false 330312500000000000000000000
(.right true 143203125000000000000000000
(.stop 127 t24358 t24378)
(.stop 127 t24358 t24377))
(.stop 159 t24358 t24373))
(.right false 330312500000000000000000000
(.stop 191 t24359 t24372)
(.stop 127 t24359 t24373)))))))
(.left false 937500000000000000000000000
(.left true 798051757812500000000000000
(.right false 330312500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t24318 t24301)
(.stop 127 t24319 t24301))
(.left false 906250000000000000000000000
(.stop 127 t24318 t24302)
(.stop 127 t24319 t24302)))
(.right false 330312500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t24320 t24301)
(.stop 127 t24323 t24301))
(.left false 906250000000000000000000000
(.stop 95 t24320 t24302)
(.stop 127 t24323 t24302))))
(.left true 798051757812500000000000000
(.right false 330312500000000000000000000
(.left false 968750000000000000000000000
(.left true 748028564453125000000000000
(.stop 127 t24324 t24301)
(.stop 127 t24325 t24301))
(.left true 748028564453125000000000000
(.stop 127 t24326 t24301)
(.stop 191 t24346 t24301)))
(.left false 968750000000000000000000000
(.right true 220312500000000000000000000
(.stop 127 t24360 t24371)
(.stop 127 t24360 t24370))
(.right true 220312500000000000000000000
(.left true 748028564453125000000000000
(.stop 127 t24326 t24371)
(.stop 127 t24346 t24371))
(.stop 127 t24376 t24370))))
(.right false 330312500000000000000000000
(.left false 968750000000000000000000000
(.left true 850401611328125000000000000
(.stop 127 t24335 t24301)
(.stop 95 t24336 t24301))
(.left true 850401611328125000000000000
(.stop 159 t24358 t24301)
(.stop 159 t24359 t24301)))
(.left false 968750000000000000000000000
(.left true 850401611328125000000000000
(.stop 127 t24335 t24302)
(.stop 127 t24336 t24302))
(.left true 850401611328125000000000000
(.stop 191 t24358 t24302)
(.stop 159 t24359 t24302)))))))))))
(.left false 875000000000000000000000000
(.left true 1147050781250000000000000000
(.right false 188750000000000000000000000
(.left false 812500000000000000000000000
(.left true 1021411132812500000000000000
(.stop 63 t24383 t24056)
(.stop 47 t24384 t24056))
(.left true 1021411132812500000000000000
(.right false 94375000000000000000000000
(.stop 63 t24385 t24200)
(.stop 63 t24385 t24202))
(.stop 63 t24386 t24056)))
(.left false 812500000000000000000000000
(.right false 283125000000000000000000000
(.left true 1021411132812500000000000000
(.stop 63 t24383 t24060)
(.stop 47 t24384 t24060))
(.left true 1021411132812500000000000000
(.stop 95 t24383 t24061)
(.stop 47 t24384 t24061)))
(.right false 283125000000000000000000000
(.left true 1021411132812500000000000000
(.stop 95 t24385 t24060)
(.stop 63 t24386 t24060))
(.left true 1021411132812500000000000000
(.right true 176250000000000000000000000
(.stop 95 t24385 t24082)
(.stop 95 t24385 t24081))
(.stop 63 t24386 t24061)))))
(.right false 188750000000000000000000000
(.left false 812500000000000000000000000
(.stop 47 t24387 t24056)
(.stop 47 t24388 t24056))
(.left false 812500000000000000000000000
(.stop 47 t24387 t24057)
(.stop 63 t24388 t24057))))
(.left true 1147050781250000000000000000
(.right false 188750000000000000000000000
(.left false 937500000000000000000000000
(.left true 1021411132812500000000000000
(.right false 94375000000000000000000000
(.stop 95 t24389 t24200)
(.left false 906250000000000000000000000
(.stop 63 t24390 t24202)
(.stop 95 t24391 t24202)))
(.stop 95 t24392 t24056))
(.left true 1021411132812500000000000000
(.right false 94375000000000000000000000
(.left false 968750000000000000000000000
(.left true 962081298828125000000000000
(.stop 95 t24393 t24200)
(.stop 63 t24394 t24200))
(.left true 962081298828125000000000000
(.right false 47187500000000000000000000
(.stop 95 t24395 t24305)
(.stop 95 t24395 t24306))
(.stop 95 t24396 t24200)))
(.left false 968750000000000000000000000
(.left true 962081298828125000000000000
(.right false 141562500000000000000000000
(.stop 95 t24393 t24293)
(.stop 95 t24393 t24294))
(.stop 95 t24394 t24202))
(.right false 141562500000000000000000000
(.left true 962081298828125000000000000
(.right true 176250000000000000000000000
(.stop 95 t24395 t24314)
(.stop 95 t24395 t24312))
(.stop 95 t24396 t24293))
(.left true 962081298828125000000000000
(.right true 176250000000000000000000000
(.stop 127 t24395 t24315)
(.stop 95 t24395 t24313))
(.stop 95 t24396 t24294)))))
(.right false 94375000000000000000000000
(.stop 95 t24397 t24200)
(.left false 968750000000000000000000000
(.stop 63 t24398 t24202)
(.stop 95 t24399 t24202)))))
(.right false 283125000000000000000000000
(.left false 937500000000000000000000000
(.left true 1021411132812500000000000000
(.right true 176250000000000000000000000
(.left false 906250000000000000000000000
(.stop 63 t24390 t24208)
(.stop 95 t24391 t24208))
(.left false 906250000000000000000000000
(.stop 95 t24390 t24207)
(.stop 95 t24391 t24207)))
(.stop 63 t24392 t24060))
(.left true 1021411132812500000000000000
(.right true 176250000000000000000000000
(.left false 968750000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t24400 t24300)
(.stop 127 t24400 t24299))
(.right true 102812500000000000000000000
(.left true 962081298828125000000000000
(.right false 235937500000000000000000000
(.stop 95 t24395 t24363)
(.stop 95 t24395 t24364))
(.stop 95 t24396 t24300))
(.left true 962081298828125000000000000
(.right false 235937500000000000000000000
(.stop 95 t24395 t24352)
(.stop 95 t24395 t24353))
(.stop 95 t24396 t24299))))
(.left false 968750000000000000000000000
(.right false 235937500000000000000000000
(.stop 95 t24400 t24297)
(.stop 95 t24400 t24298))
(.right false 235937500000000000000000000
(.left true 962081298828125000000000000
(.stop 95 t24395 t24297)
(.stop 95 t24396 t24297))
(.left true 962081298828125000000000000
(.stop 95 t24395 t24298)
(.stop 95 t24396 t24298)))))
(.right true 176250000000000000000000000
(.left false 968750000000000000000000000
(.stop 63 t24398 t24208)
(.stop 95 t24399 t24208))
(.left false 968750000000000000000000000
(.stop 63 t24398 t24207)
(.stop 95 t24399 t24207)))))
(.left false 937500000000000000000000000
(.left true 1021411132812500000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t24389 t24279)
(.stop 127 t24389 t24278))
(.left false 906250000000000000000000000
(.stop 95 t24390 t24081)
(.stop 127 t24391 t24081)))
(.stop 159 t24392 t24061))
(.left true 1021411132812500000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t24400 t24279)
(.left true 962081298828125000000000000
(.right true 55078125000000000000000000
(.stop 95 t24395 t24375)
(.stop 95 t24395 t24374))
(.stop 95 t24396 t24279)))
(.left false 968750000000000000000000000
(.stop 127 t24400 t24278)
(.left true 962081298828125000000000000
(.right false 330312500000000000000000000
(.stop 95 t24395 t24372)
(.stop 95 t24395 t24373))
(.stop 95 t24396 t24278))))
(.left false 968750000000000000000000000
(.right false 330312500000000000000000000
(.stop 95 t24400 t24301)
(.stop 127 t24400 t24302))
(.right false 330312500000000000000000000
(.left true 962081298828125000000000000
(.stop 127 t24395 t24301)
(.stop 95 t24396 t24301))
(.left true 962081298828125000000000000
(.stop 127 t24395 t24302)
(.stop 95 t24396 t24302)))))
(.right true 176250000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t24398 t24082)
(.stop 127 t24399 t24082))
(.stop 159 t24397 t24081))))))
(.right false 188750000000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t24401 t24056)
(.left true 1281997070312500000000000000
(.stop 63 t24402 t24056)
(.stop 47 t24403 t24056)))
(.left false 937500000000000000000000000
(.left true 1281997070312500000000000000
(.stop 63 t24404 t24057)
(.stop 47 t24405 t24057))
(.left true 1281997070312500000000000000
(.right false 283125000000000000000000000
(.stop 63 t24402 t24060)
(.stop 95 t24402 t24061))
(.stop 47 t24403 t24057))))))))
(.left true 532812500000000000000000000
(.right false 566250000000000000000000000
(.right true 176250000000000000000000000
(.left false 875000000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t24269 t24067)
(.right true 102812500000000000000000000
(.left true 402519531250000000000000000
(.stop 63 t24270 t24092)
(.left false 812500000000000000000000000
(.stop 95 t24272 t24092)
(.stop 95 t24273 t24092)))
(.right false 471875000000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t24270 t24211)
(.stop 95 t24271 t24211))
(.left true 402519531250000000000000000
(.stop 95 t24270 t24212)
(.stop 95 t24271 t24212)))))
(.right true 102812500000000000000000000
(.left true 309453125000000000000000000
(.stop 63 t24274 t24092)
(.left true 402519531250000000000000000
(.stop 95 t24275 t24092)
(.left false 937500000000000000000000000
(.stop 95 t24276 t24092)
(.stop 127 t24277 t24092))))
(.left true 309453125000000000000000000
(.stop 95 t24274 t24091)
(.right false 471875000000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t24275 t24211)
(.stop 127 t24280 t24211))
(.left true 402519531250000000000000000
(.stop 95 t24275 t24212)
(.stop 127 t24280 t24212))))))
(.left false 875000000000000000000000000
(.right false 471875000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t24269 t24083)
(.left true 402519531250000000000000000
(.stop 95 t24270 t24083)
(.left false 812500000000000000000000000
(.stop 127 t24272 t24083)
(.stop 127 t24273 t24083))))
(.left true 309453125000000000000000000
(.stop 95 t24269 t24084)
(.left true 402519531250000000000000000
(.stop 95 t24270 t24084)
(.right true 220312500000000000000000000
(.stop 159 t24271 t24407)
(.left false 812500000000000000000000000
(.stop 127 t24272 t24406)
(.stop 127 t24273 t24406))))))
(.right false 471875000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t24274 t24083)
(.left true 402519531250000000000000000
(.stop 95 t24275 t24083)
(.right true 220312500000000000000000000
(.stop 159 t24280 t24409)
(.stop 159 t24280 t24408))))
(.left true 309453125000000000000000000
(.stop 95 t24274 t24084)
(.left true 402519531250000000000000000
(.stop 95 t24275 t24084)
(.right true 220312500000000000000000000
(.stop 159 t24280 t24407)
(.stop 159 t24280 t24406)))))))
(.right true 176250000000000000000000000
(.left false 875000000000000000000000000
(.right true 102812500000000000000000000
(.left true 309453125000000000000000000
(.stop 63 t24269 t24098)
(.left true 402519531250000000000000000
(.stop 63 t24270 t24098)
(.stop 127 t24271 t24098)))
(.left true 309453125000000000000000000
(.stop 95 t24269 t24097)
(.left true 402519531250000000000000000
(.stop 95 t24270 t24097)
(.left false 812500000000000000000000000
(.stop 95 t24272 t24097)
(.stop 127 t24273 t24097)))))
(.right true 102812500000000000000000000
(.left true 309453125000000000000000000
(.stop 63 t24274 t24098)
(.left true 402519531250000000000000000
(.stop 95 t24275 t24098)
(.left false 937500000000000000000000000
(.stop 95 t24276 t24098)
(.stop 95 t24277 t24098))))
(.left true 309453125000000000000000000
(.stop 95 t24274 t24097)
(.left true 402519531250000000000000000
(.stop 95 t24275 t24097)
(.left false 937500000000000000000000000
(.stop 127 t24276 t24097)
(.stop 127 t24277 t24097))))))
(.left false 875000000000000000000000000
(.left true 309453125000000000000000000
(.right true 220312500000000000000000000
(.stop 95 t24269 t24086)
(.stop 95 t24269 t24085))
(.left true 402519531250000000000000000
(.right true 220312500000000000000000000
(.stop 127 t24270 t24086)
(.stop 159 t24270 t24085))
(.right true 220312500000000000000000000
(.right false 660625000000000000000000000
(.stop 159 t24271 t24220)
(.stop 191 t24271 t24216))
(.right false 660625000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t24272 t24219)
(.stop 127 t24273 t24219))
(.left false 812500000000000000000000000
(.stop 127 t24272 t24215)
(.stop 127 t24273 t24215))))))
(.left true 309453125000000000000000000
(.right true 220312500000000000000000000
(.stop 95 t24274 t24086)
(.stop 95 t24274 t24085))
(.left true 402519531250000000000000000
(.right true 220312500000000000000000000
(.stop 127 t24275 t24086)
(.stop 127 t24275 t24085))
(.right true 220312500000000000000000000
(.right false 660625000000000000000000000
(.stop 159 t24280 t24220)
(.stop 159 t24280 t24216))
(.right false 660625000000000000000000000
(.stop 159 t24280 t24219)
(.stop 159 t24280 t24215))))))))
(.left true 905078125000000000000000000
(.right false 566250000000000000000000000
(.left false 875000000000000000000000000
(.left true 700332031250000000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t24284 t24092)
(.stop 95 t24285 t24092))
(.left true 611918945312500000000000000
(.stop 95 t24282 t24092)
(.right false 471875000000000000000000000
(.stop 95 t24283 t24410)
(.stop 95 t24283 t24411))))
(.right false 471875000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t24281 t24211)
(.left true 611918945312500000000000000
(.stop 95 t24282 t24211)
(.stop 95 t24283 t24211)))
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t24284 t24212)
(.stop 95 t24285 t24212))
(.left true 611918945312500000000000000
(.stop 95 t24282 t24212)
(.stop 95 t24283 t24212)))))
(.right false 471875000000000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t24284 t24083)
(.stop 127 t24285 t24083))
(.left true 611918945312500000000000000
(.stop 127 t24282 t24083)
(.right true 220312500000000000000000000
(.stop 127 t24283 t24409)
(.stop 127 t24283 t24408))))
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t24284 t24084)
(.right true 220312500000000000000000000
(.stop 127 t24285 t24407)
(.stop 127 t24285 t24406)))
(.left true 611918945312500000000000000
(.stop 127 t24282 t24084)
(.right true 220312500000000000000000000
(.stop 127 t24283 t24407)
(.stop 127 t24283 t24406))))))
(.right true 176250000000000000000000000
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t24289 t24092)
(.stop 95 t24290 t24092))
(.right false 471875000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t24289 t24211)
(.stop 95 t24290 t24211))
(.left true 798051757812500000000000000
(.stop 95 t24289 t24212)
(.stop 95 t24290 t24212))))
(.right true 102812500000000000000000000
(.left true 798051757812500000000000000
(.right false 471875000000000000000000000
(.stop 95 t24291 t24410)
(.stop 95 t24291 t24411))
(.right false 471875000000000000000000000
(.stop 95 t24292 t24410)
(.stop 95 t24292 t24411)))
(.right false 471875000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t24291 t24211)
(.stop 95 t24292 t24211))
(.left true 798051757812500000000000000
(.stop 95 t24291 t24212)
(.stop 95 t24292 t24212)))))
(.right false 471875000000000000000000000
(.left false 812500000000000000000000000
(.left true 798051757812500000000000000
(.stop 127 t24289 t24083)
(.stop 95 t24290 t24083))
(.left true 798051757812500000000000000
(.right true 220312500000000000000000000
(.stop 127 t24291 t24409)
(.stop 159 t24291 t24408))
(.left false 843750000000000000000000000
(.stop 95 t24295 t24083)
(.stop 127 t24296 t24083))))
(.left false 812500000000000000000000000
(.left true 798051757812500000000000000
(.right true 220312500000000000000000000
(.stop 127 t24289 t24407)
(.stop 127 t24289 t24406))
(.stop 159 t24290 t24084))
(.left true 798051757812500000000000000
(.right true 220312500000000000000000000
(.stop 159 t24291 t24407)
(.stop 191 t24291 t24406))
(.right true 220312500000000000000000000
(.stop 127 t24292 t24407)
(.stop 159 t24292 t24406)))))))
(.right true 176250000000000000000000000
(.left true 700332031250000000000000000
(.right true 102812500000000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right false 471875000000000000000000000
(.stop 95 t24303 t24410)
(.stop 95 t24303 t24411))
(.right false 471875000000000000000000000
(.stop 95 t24304 t24410)
(.stop 95 t24304 t24411)))
(.left true 611918945312500000000000000
(.right false 471875000000000000000000000
(.stop 95 t24307 t24410)
(.stop 95 t24307 t24411))
(.right false 471875000000000000000000000
(.right true 55078125000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t24308 t24427)
(.stop 95 t24309 t24427))
(.left false 968750000000000000000000000
(.stop 95 t24308 t24426)
(.stop 95 t24309 t24426)))
(.right true 55078125000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t24308 t24429)
(.stop 95 t24309 t24429))
(.stop 127 t24369 t24428)))))
(.right false 471875000000000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t24303 t24211)
(.stop 127 t24304 t24211))
(.left true 611918945312500000000000000
(.stop 95 t24307 t24211)
(.left false 968750000000000000000000000
(.stop 127 t24308 t24211)
(.right true 143203125000000000000000000
(.stop 95 t24309 t24423)
(.stop 127 t24309 t24422)))))
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t24303 t24212)
(.stop 127 t24304 t24212))
(.left true 611918945312500000000000000
(.stop 95 t24307 t24212)
(.right true 143203125000000000000000000
(.stop 127 t24369 t24425)
(.stop 127 t24369 t24424))))))
(.left false 937500000000000000000000000
(.right true 102812500000000000000000000
(.left true 798051757812500000000000000
(.right false 471875000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t24318 t24410)
(.stop 95 t24319 t24410))
(.left false 906250000000000000000000000
(.stop 95 t24318 t24411)
(.stop 95 t24319 t24411)))
(.right false 471875000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t24320 t24410)
(.stop 95 t24323 t24410))
(.left false 906250000000000000000000000
(.stop 95 t24320 t24411)
(.stop 95 t24323 t24411))))
(.right false 471875000000000000000000000
(.left true 798051757812500000000000000
(.left false 906250000000000000000000000
(.stop 95 t24318 t24211)
(.stop 127 t24319 t24211))
(.left false 906250000000000000000000000
(.stop 95 t24320 t24211)
(.stop 127 t24323 t24211)))
(.left true 798051757812500000000000000
(.left false 906250000000000000000000000
(.stop 95 t24318 t24212)
(.stop 127 t24319 t24212))
(.left false 906250000000000000000000000
(.stop 95 t24320 t24212)
(.stop 127 t24323 t24212)))))
(.right true 102812500000000000000000000
(.left true 798051757812500000000000000
(.right false 471875000000000000000000000
(.left false 968750000000000000000000000
(.right true 55078125000000000000000000
(.stop 95 t24360 t24427)
(.stop 127 t24360 t24426))
(.right true 55078125000000000000000000
(.left true 748028564453125000000000000
(.stop 95 t24326 t24427)
(.left false 984375000000000000000000000
(.stop 95 t24327 t24427)
(.left true 772749328613281250000000000
(.stop 95 t24328 t24427)
(.stop 95 t24329 t24427))))
(.left true 748028564453125000000000000
(.stop 95 t24326 t24426)
(.right false 424687500000000000000000000
(.stop 95 t24346 t24432)
(.stop 95 t24346 t24433)))))
(.left false 968750000000000000000000000
(.right true 55078125000000000000000000
(.stop 95 t24360 t24429)
(.stop 127 t24360 t24428))
(.right true 55078125000000000000000000
(.left true 748028564453125000000000000
(.stop 95 t24326 t24429)
(.left false 984375000000000000000000000
(.stop 95 t24327 t24429)
(.right true 28457031250000000000000000
(.stop 95 t24332 t24435)
(.stop 95 t24332 t24434))))
(.left true 748028564453125000000000000
(.stop 95 t24326 t24428)
(.stop 127 t24346 t24428)))))
(.right false 471875000000000000000000000
(.left false 968750000000000000000000000
(.left true 850401611328125000000000000
(.stop 127 t24335 t24410)
(.stop 95 t24336 t24410))
(.left true 850401611328125000000000000
(.right true 55078125000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t24337 t24427)
(.left true 823935852050781250000000000
(.stop 95 t24338 t24427)
(.stop 95 t24339 t24427)))
(.right false 424687500000000000000000000
(.stop 95 t24358 t24432)
(.stop 95 t24358 t24433)))
(.right true 55078125000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t24340 t24427)
(.stop 95 t24351 t24427))
(.right false 424687500000000000000000000
(.stop 95 t24359 t24432)
(.stop 95 t24359 t24433)))))
(.left false 968750000000000000000000000
(.left true 850401611328125000000000000
(.right true 55078125000000000000000000
(.stop 95 t24335 t24429)
(.stop 95 t24335 t24428))
(.stop 95 t24336 t24411))
(.left true 850401611328125000000000000
(.right true 55078125000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t24337 t24429)
(.left true 823935852050781250000000000
(.stop 95 t24338 t24429)
(.stop 95 t24339 t24429)))
(.stop 127 t24358 t24428))
(.right true 55078125000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t24340 t24429)
(.stop 127 t24351 t24429))
(.stop 127 t24359 t24428))))))
(.right false 471875000000000000000000000
(.left true 798051757812500000000000000
(.left false 968750000000000000000000000
(.left true 748028564453125000000000000
(.stop 127 t24324 t24211)
(.stop 159 t24325 t24211))
(.left true 748028564453125000000000000
(.right true 143203125000000000000000000
(.stop 95 t24326 t24423)
(.stop 127 t24326 t24422))
(.right true 143203125000000000000000000
(.stop 127 t24346 t24423)
(.stop 127 t24346 t24422))))
(.left false 968750000000000000000000000
(.left true 850401611328125000000000000
(.stop 127 t24335 t24211)
(.stop 127 t24336 t24211))
(.left true 850401611328125000000000000
(.right false 424687500000000000000000000
(.stop 127 t24358 t24430)
(.stop 127 t24358 t24431))
(.right false 424687500000000000000000000
(.stop 127 t24359 t24430)
(.stop 127 t24359 t24431)))))
(.left true 798051757812500000000000000
(.left false 968750000000000000000000000
(.right true 143203125000000000000000000
(.stop 127 t24360 t24425)
(.stop 127 t24360 t24424))
(.right true 143203125000000000000000000
(.left true 748028564453125000000000000
(.stop 95 t24326 t24425)
(.stop 127 t24346 t24425))
(.stop 127 t24376 t24424)))
(.left false 968750000000000000000000000
(.left true 850401611328125000000000000
(.stop 127 t24335 t24212)
(.stop 127 t24336 t24212))
(.left true 850401611328125000000000000
(.right true 143203125000000000000000000
(.stop 127 t24358 t24425)
(.stop 127 t24358 t24424))
(.right true 143203125000000000000000000
(.stop 95 t24359 t24425)
(.stop 127 t24359 t24424)))))))))
(.left true 700332031250000000000000000
(.right false 471875000000000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t24303 t24083)
(.right true 220312500000000000000000000
(.stop 159 t24304 t24409)
(.stop 159 t24304 t24408)))
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 127 t24307 t24409)
(.stop 127 t24307 t24408))
(.right true 220312500000000000000000000
(.right false 424687500000000000000000000
(.stop 127 t24369 t24412)
(.stop 127 t24369 t24413))
(.stop 191 t24369 t24408))))
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 127 t24303 t24407)
(.stop 127 t24303 t24406))
(.right true 220312500000000000000000000
(.stop 159 t24304 t24407)
(.stop 159 t24304 t24406)))
(.right true 220312500000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t24307 t24407)
(.stop 191 t24369 t24407))
(.left true 611918945312500000000000000
(.stop 127 t24307 t24406)
(.stop 159 t24369 t24406)))))
(.right false 471875000000000000000000000
(.left false 937500000000000000000000000
(.left true 798051757812500000000000000
(.right true 220312500000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t24318 t24409)
(.stop 255 t24319 t24409))
(.right false 424687500000000000000000000
(.stop 159 t24414 t24415)
(.stop 159 t24414 t24416)))
(.right true 220312500000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t24320 t24409)
(.stop 159 t24323 t24409))
(.left false 906250000000000000000000000
(.stop 127 t24320 t24408)
(.stop 159 t24323 t24408))))
(.left true 798051757812500000000000000
(.right true 220312500000000000000000000
(.left false 968750000000000000000000000
(.right false 424687500000000000000000000
(.stop 127 t24360 t24412)
(.stop 127 t24360 t24413))
(.right false 424687500000000000000000000
(.stop 159 t24376 t24412)
(.stop 159 t24376 t24413)))
(.right false 424687500000000000000000000
(.stop 191 t24417 t24415)
(.stop 159 t24417 t24416)))
(.right true 220312500000000000000000000
(.left false 968750000000000000000000000
(.left true 850401611328125000000000000
(.stop 127 t24335 t24409)
(.stop 127 t24336 t24409))
(.left true 850401611328125000000000000
(.right false 424687500000000000000000000
(.stop 127 t24358 t24412)
(.stop 127 t24358 t24413))
(.stop 191 t24359 t24409)))
(.left false 968750000000000000000000000
(.stop 191 t24418 t24408)
(.right false 424687500000000000000000000
(.stop 127 t24419 t24415)
(.stop 127 t24419 t24416))))))
(.left false 937500000000000000000000000
(.left true 798051757812500000000000000
(.right true 220312500000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t24318 t24407)
(.stop 159 t24319 t24407))
(.left true 748028564453125000000000000
(.stop 159 t24420 t24406)
(.stop 159 t24421 t24406)))
(.right true 220312500000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t24320 t24407)
(.stop 159 t24323 t24407))
(.left false 906250000000000000000000000
(.stop 127 t24320 t24406)
(.stop 159 t24323 t24406))))
(.left true 798051757812500000000000000
(.right true 220312500000000000000000000
(.left false 968750000000000000000000000
(.left true 748028564453125000000000000
(.stop 127 t24324 t24407)
(.stop 127 t24325 t24407))
(.left true 748028564453125000000000000
(.stop 127 t24326 t24407)
(.stop 159 t24346 t24407)))
(.left false 968750000000000000000000000
(.stop 191 t24360 t24406)
(.stop 191 t24376 t24406)))
(.right true 220312500000000000000000000
(.left false 968750000000000000000000000
(.stop 255 t24418 t24407)
(.left true 850401611328125000000000000
(.stop 159 t24358 t24407)
(.stop 159 t24359 t24407)))
(.left false 968750000000000000000000000
(.stop 159 t24418 t24406)
(.stop 159 t24419 t24406)))))))))
(.left false 875000000000000000000000000
(.right true 176250000000000000000000000
(.left true 700332031250000000000000000
(.right true 102812500000000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t24284 t24098)
(.stop 95 t24285 t24098))
(.left true 611918945312500000000000000
(.stop 95 t24282 t24098)
(.stop 127 t24283 t24098)))
(.left false 812500000000000000000000000
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t24284 t24257)
(.stop 95 t24285 t24257))
(.left true 611918945312500000000000000
(.stop 95 t24284 t24258)
(.stop 95 t24285 t24258)))
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t24282 t24257)
(.stop 95 t24283 t24257))
(.left true 611918945312500000000000000
(.stop 95 t24282 t24258)
(.stop 127 t24283 t24258)))))
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t24289 t24098)
(.stop 95 t24290 t24098))
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.stop 95 t24289 t24257)
(.stop 95 t24289 t24258))
(.right false 660625000000000000000000000
(.stop 95 t24290 t24257)
(.stop 95 t24290 t24258))))
(.right true 102812500000000000000000000
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.stop 95 t24291 t24438)
(.stop 95 t24291 t24439))
(.right false 660625000000000000000000000
(.stop 95 t24292 t24438)
(.stop 95 t24292 t24439)))
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.stop 127 t24291 t24257)
(.stop 127 t24291 t24258))
(.right false 660625000000000000000000000
(.stop 95 t24292 t24257)
(.stop 95 t24292 t24258))))))
(.left true 700332031250000000000000000
(.right false 660625000000000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t24284 t24159)
(.right true 220312500000000000000000000
(.stop 127 t24285 t24220)
(.stop 159 t24285 t24219)))
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 127 t24282 t24220)
(.stop 127 t24282 t24219))
(.right true 220312500000000000000000000
(.stop 127 t24283 t24220)
(.stop 159 t24283 t24219))))
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 127 t24284 t24216)
(.stop 127 t24284 t24215))
(.right true 220312500000000000000000000
(.stop 127 t24285 t24216)
(.stop 191 t24285 t24215)))
(.right true 220312500000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t24282 t24216)
(.stop 159 t24283 t24216))
(.left true 611918945312500000000000000
(.stop 127 t24282 t24215)
(.stop 191 t24283 t24215)))))
(.left false 812500000000000000000000000
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.right true 220312500000000000000000000
(.stop 127 t24289 t24220)
(.stop 159 t24289 t24219))
(.right true 220312500000000000000000000
(.stop 159 t24289 t24216)
(.stop 191 t24289 t24215)))
(.right false 660625000000000000000000000
(.right true 220312500000000000000000000
(.stop 127 t24290 t24220)
(.stop 159 t24290 t24219))
(.right true 220312500000000000000000000
(.stop 127 t24290 t24216)
(.stop 159 t24290 t24215))))
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.right true 220312500000000000000000000
(.stop 159 t24291 t24220)
(.stop 191 t24291 t24219))
(.right true 220312500000000000000000000
(.stop 191 t24291 t24216)
(.left true 748028564453125000000000000
(.stop 159 t24436 t24215)
(.stop 159 t24437 t24215))))
(.right false 660625000000000000000000000
(.right true 220312500000000000000000000
(.stop 159 t24292 t24220)
(.stop 191 t24292 t24219))
(.right true 220312500000000000000000000
(.stop 159 t24292 t24216)
(.stop 255 t24292 t24215)))))))
(.right true 176250000000000000000000000
(.left true 700332031250000000000000000
(.right true 102812500000000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t24303 t24098)
(.right false 660625000000000000000000000
(.stop 127 t24304 t24438)
(.right true 55078125000000000000000000
(.stop 95 t24304 t24455)
(.stop 95 t24304 t24454))))
(.left true 611918945312500000000000000
(.right true 55078125000000000000000000
(.stop 95 t24307 t24457)
(.stop 95 t24307 t24456))
(.right true 55078125000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t24308 t24457)
(.right false 660625000000000000000000000
(.stop 95 t24309 t24459)
(.stop 95 t24309 t24455)))
(.right false 660625000000000000000000000
(.stop 127 t24369 t24458)
(.stop 95 t24369 t24454)))))
(.left false 937500000000000000000000000
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t24303 t24257)
(.stop 127 t24304 t24257))
(.left true 611918945312500000000000000
(.stop 95 t24303 t24258)
(.stop 127 t24304 t24258)))
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t24307 t24257)
(.right true 143203125000000000000000000
(.stop 95 t24369 t24451)
(.stop 127 t24369 t24450)))
(.left true 611918945312500000000000000
(.stop 95 t24307 t24258)
(.right true 143203125000000000000000000
(.stop 95 t24369 t24453)
(.stop 95 t24369 t24452))))))
(.right true 102812500000000000000000000
(.left false 937500000000000000000000000
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.right true 55078125000000000000000000
(.stop 95 t24414 t24459)
(.stop 95 t24414 t24458))
(.right true 55078125000000000000000000
(.stop 95 t24414 t24455)
(.stop 95 t24414 t24454)))
(.right false 660625000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t24320 t24438)
(.stop 95 t24323 t24438))
(.left false 906250000000000000000000000
(.stop 95 t24320 t24439)
(.stop 95 t24323 t24439))))
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.right true 55078125000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t24360 t24459)
(.left true 748028564453125000000000000
(.stop 95 t24326 t24459)
(.right true 28457031250000000000000000
(.stop 127 t24346 t24461)
(.stop 95 t24346 t24460))))
(.left false 968750000000000000000000000
(.stop 95 t24360 t24458)
(.left true 748028564453125000000000000
(.stop 95 t24326 t24458)
(.stop 127 t24346 t24458))))
(.right true 55078125000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t24360 t24455)
(.left true 748028564453125000000000000
(.stop 95 t24326 t24455)
(.right true 28457031250000000000000000
(.stop 127 t24346 t24463)
(.stop 95 t24346 t24462))))
(.left false 968750000000000000000000000
(.stop 95 t24360 t24454)
(.left true 748028564453125000000000000
(.stop 95 t24326 t24454)
(.stop 95 t24346 t24454)))))
(.right false 660625000000000000000000000
(.left false 968750000000000000000000000
(.right true 55078125000000000000000000
(.stop 127 t24418 t24459)
(.stop 95 t24418 t24458))
(.right true 55078125000000000000000000
(.left true 850401611328125000000000000
(.left false 984375000000000000000000000
(.stop 95 t24337 t24459)
(.right true 28457031250000000000000000
(.stop 95 t24350 t24461)
(.stop 95 t24350 t24460)))
(.left false 984375000000000000000000000
(.stop 95 t24340 t24459)
(.stop 127 t24351 t24459)))
(.left true 850401611328125000000000000
(.stop 127 t24358 t24458)
(.stop 95 t24359 t24458))))
(.left false 968750000000000000000000000
(.right true 55078125000000000000000000
(.left true 850401611328125000000000000
(.stop 95 t24335 t24455)
(.stop 95 t24336 t24455))
(.stop 95 t24418 t24454))
(.right true 55078125000000000000000000
(.left true 850401611328125000000000000
(.left false 984375000000000000000000000
(.stop 95 t24337 t24455)
(.right true 28457031250000000000000000
(.stop 95 t24350 t24463)
(.stop 95 t24350 t24462)))
(.left false 984375000000000000000000000
(.stop 95 t24340 t24455)
(.stop 127 t24351 t24455)))
(.left true 850401611328125000000000000
(.stop 95 t24358 t24454)
(.stop 95 t24359 t24454)))))))
(.left false 937500000000000000000000000
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t24318 t24257)
(.stop 127 t24319 t24257))
(.right true 143203125000000000000000000
(.stop 127 t24414 t24453)
(.stop 127 t24414 t24452)))
(.right false 660625000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t24320 t24257)
(.stop 127 t24323 t24257))
(.left false 906250000000000000000000000
(.stop 95 t24320 t24258)
(.stop 127 t24323 t24258))))
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.left false 968750000000000000000000000
(.right true 143203125000000000000000000
(.stop 127 t24360 t24451)
(.stop 127 t24360 t24450))
(.right true 143203125000000000000000000
(.stop 127 t24376 t24451)
(.stop 127 t24376 t24450)))
(.right true 143203125000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t24360 t24453)
(.stop 127 t24376 t24453))
(.stop 127 t24417 t24452)))
(.right false 660625000000000000000000000
(.left false 968750000000000000000000000
(.left true 850401611328125000000000000
(.stop 127 t24335 t24257)
(.stop 127 t24336 t24257))
(.left true 850401611328125000000000000
(.right true 143203125000000000000000000
(.stop 95 t24358 t24451)
(.stop 95 t24358 t24450))
(.right true 143203125000000000000000000
(.stop 95 t24359 t24451)
(.stop 95 t24359 t24450))))
(.left false 968750000000000000000000000
(.right true 143203125000000000000000000
(.stop 95 t24418 t24453)
(.stop 95 t24418 t24452))
(.right true 143203125000000000000000000
(.stop 127 t24419 t24453)
(.stop 127 t24419 t24452))))))))
(.left true 700332031250000000000000000
(.right true 220312500000000000000000000
(.left false 937500000000000000000000000
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t24303 t24220)
(.stop 159 t24304 t24220))
(.left true 611918945312500000000000000
(.stop 127 t24303 t24216)
(.stop 159 t24304 t24216)))
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t24307 t24220)
(.stop 159 t24369 t24220))
(.left true 611918945312500000000000000
(.stop 127 t24307 t24216)
(.stop 159 t24369 t24216))))
(.right false 660625000000000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t24303 t24219)
(.stop 159 t24304 t24219))
(.left true 611918945312500000000000000
(.stop 127 t24307 t24219)
(.stop 159 t24369 t24219)))
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t24303 t24215)
(.stop 191 t24304 t24215))
(.left true 611918945312500000000000000
(.stop 127 t24307 t24215)
(.stop 159 t24369 t24215)))))
(.left false 937500000000000000000000000
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.right true 220312500000000000000000000
(.left false 906250000000000000000000000
(.stop 159 t24318 t24220)
(.stop 159 t24319 t24220))
(.left true 748028564453125000000000000
(.stop 159 t24420 t24219)
(.stop 159 t24421 t24219)))
(.right true 220312500000000000000000000
(.right true 201953125000000000000000000
(.stop 127 t24414 t24441)
(.stop 159 t24414 t24440))
(.left true 748028564453125000000000000
(.stop 159 t24420 t24215)
(.stop 159 t24421 t24215))))
(.right false 660625000000000000000000000
(.right true 220312500000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t24320 t24220)
(.stop 159 t24323 t24220))
(.left true 850401611328125000000000000
(.stop 159 t24442 t24219)
(.stop 159 t24443 t24219)))
(.right true 220312500000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t24320 t24216)
(.stop 159 t24323 t24216))
(.left true 850401611328125000000000000
(.stop 159 t24442 t24215)
(.stop 159 t24443 t24215)))))
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.right true 220312500000000000000000000
(.right true 201953125000000000000000000
(.stop 159 t24417 t24447)
(.stop 191 t24417 t24446))
(.left true 748028564453125000000000000
(.stop 159 t24444 t24219)
(.stop 191 t24445 t24219)))
(.right true 220312500000000000000000000
(.right true 201953125000000000000000000
(.stop 159 t24417 t24441)
(.stop 159 t24417 t24440))
(.left true 748028564453125000000000000
(.stop 159 t24444 t24215)
(.stop 191 t24445 t24215))))
(.right false 660625000000000000000000000
(.right true 220312500000000000000000000
(.left false 968750000000000000000000000
(.stop 159 t24418 t24220)
(.stop 159 t24419 t24220))
(.left false 968750000000000000000000000
(.stop 159 t24418 t24219)
(.stop 159 t24419 t24219)))
(.right true 220312500000000000000000000
(.left false 968750000000000000000000000
(.stop 159 t24418 t24216)
(.stop 159 t24419 t24216))
(.left true 850401611328125000000000000
(.stop 191 t24448 t24215)
(.stop 159 t24449 t24215))))))))))
(.left false 875000000000000000000000000
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.right true 176250000000000000000000000
(.left false 812500000000000000000000000
(.left true 1021411132812500000000000000
(.right false 471875000000000000000000000
(.stop 63 t24383 t24255)
(.stop 63 t24383 t24256))
(.stop 63 t24384 t24067))
(.left true 1021411132812500000000000000
(.right false 471875000000000000000000000
(.stop 95 t24385 t24255)
(.stop 127 t24385 t24256))
(.stop 95 t24386 t24067)))
(.left false 812500000000000000000000000
(.right false 471875000000000000000000000
(.left true 1021411132812500000000000000
(.stop 63 t24383 t24083)
(.stop 47 t24384 t24083))
(.left true 1021411132812500000000000000
(.stop 95 t24383 t24084)
(.stop 63 t24384 t24084)))
(.right false 471875000000000000000000000
(.left true 1021411132812500000000000000
(.stop 95 t24385 t24083)
(.stop 63 t24386 t24083))
(.left true 1021411132812500000000000000
(.stop 127 t24385 t24084)
(.stop 63 t24386 t24084)))))
(.left false 812500000000000000000000000
(.stop 47 t24387 t24063)
(.left true 1281997070312500000000000000
(.stop 63 t24464 t24063)
(.stop 47 t24465 t24063))))
(.left true 1147050781250000000000000000
(.right true 176250000000000000000000000
(.left false 812500000000000000000000000
(.left true 1021411132812500000000000000
(.right true 102812500000000000000000000
(.stop 63 t24383 t24098)
(.stop 95 t24383 t24097))
(.stop 63 t24384 t24071))
(.left true 1021411132812500000000000000
(.right true 102812500000000000000000000
(.stop 95 t24385 t24098)
(.right false 660625000000000000000000000
(.stop 95 t24385 t24257)
(.stop 95 t24385 t24258)))
(.stop 95 t24386 t24071)))
(.left false 812500000000000000000000000
(.left true 1021411132812500000000000000
(.right false 660625000000000000000000000
(.stop 95 t24383 t24159)
(.stop 127 t24383 t24160))
(.stop 63 t24384 t24070))
(.left true 1021411132812500000000000000
(.right false 660625000000000000000000000
(.stop 159 t24385 t24159)
(.right true 220312500000000000000000000
(.stop 127 t24385 t24216)
(.stop 127 t24385 t24215)))
(.stop 95 t24386 t24070))))
(.left false 812500000000000000000000000
(.stop 63 t24387 t24065)
(.left true 1281997070312500000000000000
(.stop 63 t24464 t24065)
(.stop 47 t24465 t24065)))))
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.right true 176250000000000000000000000
(.left false 937500000000000000000000000
(.left true 1021411132812500000000000000
(.right true 102812500000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t24389 t24410)
(.stop 95 t24389 t24411))
(.right false 471875000000000000000000000
(.stop 127 t24389 t24211)
(.stop 127 t24389 t24212)))
(.right false 471875000000000000000000000
(.stop 95 t24392 t24255)
(.stop 95 t24392 t24256)))
(.left true 1021411132812500000000000000
(.right true 102812500000000000000000000
(.right false 471875000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t24400 t24410)
(.left true 962081298828125000000000000
(.right true 55078125000000000000000000
(.stop 95 t24395 t24427)
(.stop 95 t24395 t24426))
(.stop 95 t24396 t24410)))
(.left false 968750000000000000000000000
(.stop 95 t24400 t24411)
(.left true 962081298828125000000000000
(.right true 55078125000000000000000000
(.stop 95 t24395 t24429)
(.stop 95 t24395 t24428))
(.stop 95 t24396 t24411))))
(.right false 471875000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t24400 t24211)
(.left true 962081298828125000000000000
(.stop 127 t24395 t24211)
(.stop 95 t24396 t24211)))
(.left false 968750000000000000000000000
(.stop 127 t24400 t24212)
(.left true 962081298828125000000000000
(.stop 127 t24395 t24212)
(.stop 95 t24396 t24212)))))
(.right true 102812500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t24398 t24092)
(.right false 471875000000000000000000000
(.stop 95 t24399 t24410)
(.stop 95 t24399 t24411)))
(.right false 471875000000000000000000000
(.stop 95 t24397 t24211)
(.stop 95 t24397 t24212)))))
(.left false 937500000000000000000000000
(.right false 471875000000000000000000000
(.left true 1021411132812500000000000000
(.left false 906250000000000000000000000
(.stop 95 t24390 t24083)
(.stop 127 t24391 t24083))
(.stop 95 t24392 t24083))
(.left true 1021411132812500000000000000
(.left false 906250000000000000000000000
(.stop 127 t24390 t24084)
(.stop 159 t24391 t24084))
(.stop 95 t24392 t24084)))
(.right false 471875000000000000000000000
(.left true 1021411132812500000000000000
(.left false 968750000000000000000000000
(.left true 962081298828125000000000000
(.stop 127 t24393 t24083)
(.stop 95 t24394 t24083))
(.left true 962081298828125000000000000
(.right true 220312500000000000000000000
(.stop 127 t24395 t24409)
(.stop 127 t24395 t24408))
(.stop 127 t24396 t24083)))
(.stop 159 t24397 t24083))
(.left true 1021411132812500000000000000
(.right true 220312500000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t24400 t24407)
(.stop 191 t24466 t24407))
(.left false 968750000000000000000000000
(.stop 127 t24400 t24406)
(.stop 159 t24466 t24406)))
(.stop 159 t24397 t24084)))))
(.left false 937500000000000000000000000
(.left true 1281997070312500000000000000
(.right true 176250000000000000000000000
(.stop 63 t24404 t24067)
(.stop 63 t24404 t24066))
(.stop 47 t24405 t24063))
(.right true 176250000000000000000000000
(.left true 1281997070312500000000000000
(.right false 471875000000000000000000000
(.stop 63 t24402 t24255)
(.stop 63 t24402 t24256))
(.stop 47 t24403 t24067))
(.left true 1281997070312500000000000000
(.stop 95 t24402 t24066)
(.stop 47 t24403 t24066)))))
(.left true 1147050781250000000000000000
(.right true 176250000000000000000000000
(.left false 937500000000000000000000000
(.left true 1021411132812500000000000000
(.right true 102812500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t24390 t24098)
(.stop 127 t24391 t24098))
(.right false 660625000000000000000000000
(.stop 127 t24389 t24257)
(.stop 127 t24389 t24258)))
(.right true 102812500000000000000000000
(.stop 95 t24392 t24098)
(.stop 95 t24392 t24097)))
(.left true 1021411132812500000000000000
(.right true 102812500000000000000000000
(.left false 968750000000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t24400 t24438)
(.left true 962081298828125000000000000
(.stop 95 t24393 t24439)
(.stop 95 t24394 t24439)))
(.right false 660625000000000000000000000
(.left true 962081298828125000000000000
(.right true 55078125000000000000000000
(.stop 95 t24395 t24459)
(.stop 95 t24395 t24458))
(.stop 95 t24396 t24438))
(.left true 962081298828125000000000000
(.right true 55078125000000000000000000
(.stop 95 t24395 t24455)
(.stop 95 t24395 t24454))
(.stop 95 t24396 t24439))))
(.right false 660625000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t24400 t24257)
(.left true 962081298828125000000000000
(.stop 127 t24395 t24257)
(.stop 95 t24396 t24257)))
(.left false 968750000000000000000000000
(.stop 127 t24400 t24258)
(.left true 962081298828125000000000000
(.stop 127 t24395 t24258)
(.stop 95 t24396 t24258)))))
(.right true 102812500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t24398 t24098)
(.stop 127 t24399 t24098))
(.right false 660625000000000000000000000
(.stop 95 t24397 t24257)
(.stop 95 t24397 t24258)))))
(.left false 937500000000000000000000000
(.left true 1021411132812500000000000000
(.right false 660625000000000000000000000
(.right true 220312500000000000000000000
(.stop 159 t24389 t24220)
(.stop 159 t24389 t24219))
(.right true 220312500000000000000000000
(.stop 159 t24389 t24216)
(.stop 159 t24389 t24215)))
(.right false 660625000000000000000000000
(.stop 95 t24392 t24159)
(.stop 95 t24392 t24160)))
(.left true 1021411132812500000000000000
(.right false 660625000000000000000000000
(.right true 220312500000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t24400 t24220)
(.stop 159 t24466 t24220))
(.left false 968750000000000000000000000
(.stop 127 t24400 t24219)
(.stop 127 t24466 t24219)))
(.right true 220312500000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t24400 t24216)
(.stop 127 t24466 t24216))
(.stop 191 t24467 t24215)))
(.right false 660625000000000000000000000
(.stop 159 t24397 t24159)
(.stop 159 t24397 t24160)))))
(.left false 937500000000000000000000000
(.right true 176250000000000000000000000
(.left true 1281997070312500000000000000
(.stop 63 t24404 t24071)
(.stop 47 t24405 t24071))
(.left true 1281997070312500000000000000
(.stop 63 t24404 t24070)
(.stop 47 t24405 t24070)))
(.right true 176250000000000000000000000
(.left true 1281997070312500000000000000
(.right true 102812500000000000000000000
(.stop 63 t24402 t24098)
(.stop 63 t24402 t24097))
(.stop 63 t24403 t24071))
(.left true 1281997070312500000000000000
(.stop 95 t24402 t24070)
(.stop 47 t24403 t24070)))))))))))
(.left false 750000000000000000000000000
(.left true 2915312500000000000000000000
(.left true 2096328125000000000000000000
(.left false 625000000000000000000000000
(.right false 377500000000000000000000000
(.stop 31 t24468 t24126)
(.left true 1742675781250000000000000000
(.stop 31 t24469 t24186)
(.stop 23 t24470 t24186)))
(.right false 377500000000000000000000000
(.left true 1742675781250000000000000000
(.stop 31 t24471 t24126)
(.stop 23 t24472 t24126))
(.left true 1742675781250000000000000000
(.stop 47 t24471 t24186)
(.stop 23 t24472 t24186))))
(.left false 625000000000000000000000000
(.stop 31 t24473 t24189)
(.right false 377500000000000000000000000
(.stop 23 t24474 t24126)
(.stop 23 t24474 t24186))))
(.left true 3883203125000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t24475 t24189)
(.stop 23 t24476 t24189))
(.left false 625000000000000000000000000
(.stop 15 t24477 t24189)
(.stop 15 t24478 t24189))))
(.left true 2915312500000000000000000000
(.left true 2096328125000000000000000000
(.left false 875000000000000000000000000
(.right false 377500000000000000000000000
(.left true 1742675781250000000000000000
(.stop 47 t24479 t24126)
(.stop 31 t24480 t24126))
(.left true 1742675781250000000000000000
(.right false 566250000000000000000000000
(.stop 47 t24479 t24063)
(.stop 47 t24479 t24065))
(.stop 31 t24480 t24186)))
(.right false 377500000000000000000000000
(.left true 1742675781250000000000000000
(.left false 937500000000000000000000000
(.stop 47 t24481 t24126)
(.stop 63 t24482 t24126))
(.stop 31 t24483 t24126))
(.left true 1742675781250000000000000000
(.right false 566250000000000000000000000
(.left false 937500000000000000000000000
(.stop 47 t24481 t24063)
(.stop 47 t24482 t24063))
(.left false 937500000000000000000000000
(.stop 47 t24481 t24065)
(.stop 47 t24482 t24065)))
(.right false 566250000000000000000000000
(.stop 31 t24483 t24063)
(.stop 31 t24483 t24065)))))
(.left false 875000000000000000000000000
(.right false 377500000000000000000000000
(.stop 31 t24484 t24126)
(.stop 31 t24484 t24186))
(.right false 377500000000000000000000000
(.left true 2487207031250000000000000000
(.stop 23 t24485 t24126)
(.stop 23 t24486 t24126))
(.left true 2487207031250000000000000000
(.stop 23 t24485 t24186)
(.stop 23 t24486 t24186)))))
(.left false 875000000000000000000000000
(.left true 3883203125000000000000000000
(.stop 23 t24487 t24189)
(.stop 15 t24488 t24189))
(.left true 3883203125000000000000000000
(.left true 3380644531250000000000000000
(.stop 23 t24489 t24189)
(.stop 15 t24490 t24189))
(.left true 4422988281250000000000000000
(.stop 15 t24491 t24189)
(.stop 11 t24492 t24189))))))))

theorem tree01_ok : Route.test 92 359 60097701386406 tree01 x0 y1 = true := by
  decide +kernel

def tree00 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1426250000000000000000000000
(.left false 250000000000000000000000000
(.right false 377500000000000000000000000
(.left true 532812500000000000000000000
(.right false 188750000000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t24119 t24099)
(.stop 63 t24120 t24099))
(.left false 125000000000000000000000000
(.left true 309453125000000000000000000
(.stop 63 t24128 t24493)
(.stop 63 t24129 t24493))
(.left true 309453125000000000000000000
(.right false 283125000000000000000000000
(.stop 47 t24121 t24100)
(.stop 63 t24121 t24101))
(.right false 283125000000000000000000000
(.stop 47 t24122 t24100)
(.stop 63 t24122 t24101)))))
(.left true 905078125000000000000000000
(.left false 125000000000000000000000000
(.right false 188750000000000000000000000
(.stop 47 t24123 t24099)
(.stop 47 t24123 t24493))
(.right false 188750000000000000000000000
(.stop 47 t24124 t24099)
(.stop 63 t24124 t24493)))
(.left false 125000000000000000000000000
(.stop 31 t24125 t24494)
(.stop 47 t24127 t24494))))
(.left true 532812500000000000000000000
(.right false 566250000000000000000000000
(.left false 125000000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t24128 t24102)
(.right false 471875000000000000000000000
(.stop 63 t24129 t24103)
(.stop 63 t24129 t24104)))
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.stop 63 t24121 t24103)
(.stop 95 t24121 t24104))
(.left true 402519531250000000000000000
(.right false 471875000000000000000000000
(.stop 63 t24130 t24103)
(.stop 63 t24130 t24104))
(.right false 471875000000000000000000000
(.stop 63 t24131 t24103)
(.stop 63 t24131 t24104)))))
(.left false 125000000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t24128 t24105)
(.left true 402519531250000000000000000
(.stop 95 t24132 t24105)
(.stop 63 t24133 t24105)))
(.left true 309453125000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t24495 t24105)
(.stop 95 t24496 t24105))
(.left true 402519531250000000000000000
(.left false 187500000000000000000000000
(.stop 95 t24497 t24105)
(.stop 95 t24498 t24105))
(.left false 187500000000000000000000000
(.stop 63 t24499 t24105)
(.stop 95 t24500 t24105))))))
(.left true 905078125000000000000000000
(.right false 566250000000000000000000000
(.left false 125000000000000000000000000
(.left true 700332031250000000000000000
(.stop 47 t24136 t24102)
(.stop 47 t24137 t24102))
(.left true 700332031250000000000000000
(.stop 63 t24134 t24102)
(.stop 47 t24135 t24102)))
(.left false 125000000000000000000000000
(.left true 700332031250000000000000000
(.stop 63 t24136 t24105)
(.stop 47 t24137 t24105))
(.left true 700332031250000000000000000
(.left false 187500000000000000000000000
(.stop 63 t24138 t24105)
(.stop 63 t24139 t24105))
(.stop 47 t24135 t24105))))
(.right false 566250000000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t24125 t24102)
(.stop 47 t24127 t24102))
(.left false 125000000000000000000000000
(.stop 47 t24125 t24105)
(.stop 63 t24127 t24105))))))
(.right false 377500000000000000000000000
(.left true 532812500000000000000000000
(.left false 375000000000000000000000000
(.right false 188750000000000000000000000
(.left true 309453125000000000000000000
(.stop 63 t24142 t24099)
(.stop 63 t24143 t24099))
(.left true 309453125000000000000000000
(.right false 283125000000000000000000000
(.stop 63 t24142 t24100)
(.stop 95 t24142 t24101))
(.right false 283125000000000000000000000
(.stop 63 t24143 t24100)
(.left true 402519531250000000000000000
(.stop 63 t24144 t24101)
(.stop 63 t24145 t24101)))))
(.right false 188750000000000000000000000
(.left true 309453125000000000000000000
(.stop 63 t24146 t24099)
(.right false 94375000000000000000000000
(.stop 63 t24501 t24111)
(.stop 63 t24501 t24112)))
(.right false 283125000000000000000000000
(.left true 309453125000000000000000000
(.stop 63 t24146 t24100)
(.left true 402519531250000000000000000
(.stop 63 t24147 t24100)
(.stop 63 t24148 t24100)))
(.left true 309453125000000000000000000
(.stop 95 t24146 t24101)
(.left true 402519531250000000000000000
(.stop 95 t24147 t24101)
(.stop 95 t24148 t24101))))))
(.left true 905078125000000000000000000
(.left false 375000000000000000000000000
(.right false 188750000000000000000000000
(.stop 47 t24161 t24099)
(.left true 700332031250000000000000000
(.stop 63 t24162 t24493)
(.stop 47 t24163 t24493)))
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.stop 47 t24164 t24099)
(.stop 47 t24165 t24099))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.stop 63 t24164 t24100)
(.stop 63 t24164 t24101))
(.stop 95 t24165 t24493))))
(.left false 375000000000000000000000000
(.left true 1147050781250000000000000000
(.stop 47 t24168 t24494)
(.stop 31 t24169 t24494))
(.left true 1147050781250000000000000000
(.right false 188750000000000000000000000
(.stop 47 t24170 t24099)
(.stop 47 t24170 t24493))
(.stop 31 t24171 t24494)))))
(.left true 532812500000000000000000000
(.right false 566250000000000000000000000
(.left false 375000000000000000000000000
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t24142 t24103)
(.stop 95 t24142 t24104))
(.left true 402519531250000000000000000
(.right false 471875000000000000000000000
(.stop 95 t24144 t24103)
(.left false 312500000000000000000000000
(.stop 63 t24153 t24104)
(.stop 95 t24154 t24104)))
(.right false 471875000000000000000000000
(.stop 95 t24145 t24103)
(.left false 312500000000000000000000000
(.stop 63 t24149 t24104)
(.stop 63 t24150 t24104)))))
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t24146 t24103)
(.stop 127 t24146 t24104))
(.right false 471875000000000000000000000
(.left true 402519531250000000000000000
(.stop 127 t24147 t24103)
(.stop 127 t24148 t24103))
(.left true 402519531250000000000000000
(.stop 191 t24147 t24104)
(.left false 437500000000000000000000000
(.stop 95 t24151 t24104)
(.stop 95 t24152 t24104))))))
(.left false 375000000000000000000000000
(.left true 309453125000000000000000000
(.left false 312500000000000000000000000
(.stop 127 t24502 t24105)
(.stop 127 t24503 t24105))
(.left false 312500000000000000000000000
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.stop 95 t24153 t24109)
(.stop 95 t24153 t24110))
(.right false 660625000000000000000000000
(.stop 63 t24149 t24109)
(.stop 95 t24149 t24110)))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.stop 95 t24154 t24109)
(.stop 95 t24154 t24110))
(.right false 660625000000000000000000000
(.stop 95 t24150 t24109)
(.stop 95 t24150 t24110)))))
(.left true 309453125000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t24146 t24109)
(.stop 159 t24146 t24110))
(.left true 402519531250000000000000000
(.left false 437500000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t24157 t24109)
(.stop 95 t24157 t24110))
(.right false 660625000000000000000000000
(.stop 95 t24158 t24109)
(.stop 127 t24158 t24110)))
(.left false 437500000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t24151 t24109)
(.stop 127 t24151 t24110))
(.right false 660625000000000000000000000
(.stop 127 t24152 t24109)
(.stop 159 t24152 t24110)))))))
(.left true 905078125000000000000000000
(.left false 375000000000000000000000000
(.right false 566250000000000000000000000
(.left true 700332031250000000000000000
(.left false 312500000000000000000000000
(.stop 63 t24172 t24102)
(.stop 95 t24173 t24102))
(.stop 63 t24163 t24102))
(.left true 700332031250000000000000000
(.left false 312500000000000000000000000
(.stop 95 t24172 t24105)
(.right false 660625000000000000000000000
(.stop 63 t24173 t24109)
(.stop 95 t24173 t24110)))
(.left false 312500000000000000000000000
(.stop 47 t24174 t24105)
(.stop 63 t24175 t24105))))
(.right false 566250000000000000000000000
(.left true 700332031250000000000000000
(.right false 471875000000000000000000000
(.stop 127 t24164 t24103)
(.left false 437500000000000000000000000
(.stop 63 t24176 t24104)
(.stop 95 t24177 t24104)))
(.left false 437500000000000000000000000
(.stop 63 t24166 t24102)
(.stop 95 t24167 t24102)))
(.left true 700332031250000000000000000
(.left false 437500000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t24176 t24109)
(.stop 95 t24176 t24110))
(.right false 660625000000000000000000000
(.stop 95 t24177 t24109)
(.stop 127 t24177 t24110)))
(.left false 437500000000000000000000000
(.stop 127 t24166 t24105)
(.right false 660625000000000000000000000
(.stop 63 t24167 t24109)
(.stop 95 t24167 t24110))))))
(.left false 375000000000000000000000000
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.stop 47 t24168 t24102)
(.stop 31 t24169 t24102))
(.left true 1147050781250000000000000000
(.stop 47 t24168 t24105)
(.stop 31 t24169 t24105)))
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.stop 47 t24170 t24102)
(.stop 31 t24171 t24102))
(.left true 1147050781250000000000000000
(.left false 437500000000000000000000000
(.stop 47 t24182 t24105)
(.stop 47 t24183 t24105))
(.stop 31 t24171 t24105))))))))
(.left true 2915312500000000000000000000
(.left false 250000000000000000000000000
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.stop 31 t24184 t24494)
(.left false 125000000000000000000000000
(.stop 31 t24185 t24504)
(.stop 31 t24187 t24504)))
(.right false 377500000000000000000000000
(.stop 23 t24188 t24494)
(.stop 23 t24188 t24504)))
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.left false 375000000000000000000000000
(.stop 31 t24190 t24494)
(.stop 31 t24191 t24494))
(.left false 375000000000000000000000000
(.stop 31 t24190 t24504)
(.stop 47 t24191 t24504)))
(.right false 377500000000000000000000000
(.stop 23 t24505 t24494)
(.stop 23 t24505 t24504))))
(.left false 250000000000000000000000000
(.left true 3883203125000000000000000000
(.stop 23 t24194 t24506)
(.stop 15 t24195 t24506))
(.left true 3883203125000000000000000000
(.stop 23 t24196 t24506)
(.stop 23 t24197 t24506)))))
(.left true 1426250000000000000000000000
(.left false 750000000000000000000000000
(.right false 377500000000000000000000000
(.left true 532812500000000000000000000
(.right false 188750000000000000000000000
(.left false 625000000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t24198 t24099)
(.right false 94375000000000000000000000
(.stop 63 t24199 t24111)
(.left true 402519531250000000000000000
(.stop 63 t24201 t24112)
(.stop 63 t24203 t24112))))
(.left true 309453125000000000000000000
(.right false 94375000000000000000000000
(.stop 63 t24204 t24111)
(.stop 63 t24204 t24112))
(.right false 94375000000000000000000000
(.left true 402519531250000000000000000
(.stop 63 t24205 t24111)
(.stop 63 t24206 t24111))
(.left true 402519531250000000000000000
(.stop 95 t24205 t24112)
(.stop 95 t24206 t24112)))))
(.left false 625000000000000000000000000
(.right false 283125000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t24198 t24100)
(.left true 402519531250000000000000000
(.stop 95 t24201 t24100)
(.stop 95 t24203 t24100)))
(.left true 309453125000000000000000000
(.stop 95 t24198 t24101)
(.left true 402519531250000000000000000
(.stop 95 t24201 t24101)
(.left false 562500000000000000000000000
(.stop 95 t24209 t24101)
(.stop 95 t24210 t24101)))))
(.right false 283125000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t24204 t24100)
(.left true 402519531250000000000000000
(.stop 95 t24205 t24100)
(.left false 687500000000000000000000000
(.stop 95 t24213 t24100)
(.stop 95 t24214 t24100))))
(.left true 309453125000000000000000000
(.stop 95 t24204 t24101)
(.left true 402519531250000000000000000
(.stop 127 t24205 t24101)
(.left false 687500000000000000000000000
(.stop 95 t24213 t24101)
(.stop 127 t24214 t24101)))))))
(.left true 905078125000000000000000000
(.left false 625000000000000000000000000
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.stop 95 t24221 t24099)
(.stop 95 t24222 t24099))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.stop 95 t24221 t24100)
(.left false 562500000000000000000000000
(.stop 63 t24223 t24101)
(.stop 95 t24224 t24101)))
(.right false 283125000000000000000000000
(.stop 95 t24222 t24100)
(.left false 562500000000000000000000000
(.stop 63 t24225 t24101)
(.stop 63 t24226 t24101)))))
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.right false 94375000000000000000000000
(.stop 95 t24227 t24111)
(.left false 687500000000000000000000000
(.stop 63 t24228 t24112)
(.stop 95 t24229 t24112)))
(.left false 687500000000000000000000000
(.stop 63 t24230 t24099)
(.right false 94375000000000000000000000
(.stop 63 t24231 t24111)
(.stop 63 t24231 t24112))))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t24228 t24100)
(.stop 159 t24229 t24100))
(.left false 687500000000000000000000000
(.stop 95 t24228 t24101)
(.left true 611918945312500000000000000
(.stop 95 t24232 t24101)
(.stop 95 t24233 t24101))))
(.right false 283125000000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t24230 t24100)
(.stop 127 t24231 t24100))
(.left false 687500000000000000000000000
(.stop 95 t24230 t24101)
(.left true 798051757812500000000000000
(.stop 95 t24234 t24101)
(.stop 63 t24235 t24101)))))))
(.left false 625000000000000000000000000
(.left true 1147050781250000000000000000
(.right false 188750000000000000000000000
(.stop 47 t24238 t24099)
(.left false 562500000000000000000000000
(.stop 47 t24239 t24493)
(.stop 47 t24240 t24493)))
(.stop 47 t24241 t24494))
(.left true 1147050781250000000000000000
(.right false 188750000000000000000000000
(.left false 687500000000000000000000000
(.stop 47 t24242 t24099)
(.stop 63 t24243 t24099))
(.left false 687500000000000000000000000
(.stop 63 t24242 t24493)
(.right false 283125000000000000000000000
(.stop 63 t24243 t24100)
(.stop 63 t24243 t24101))))
(.right false 188750000000000000000000000
(.stop 47 t24244 t24099)
(.stop 47 t24244 t24493))))))
(.left true 532812500000000000000000000
(.right false 566250000000000000000000000
(.left false 625000000000000000000000000
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t24198 t24103)
(.stop 127 t24198 t24104))
(.right false 471875000000000000000000000
(.left true 402519531250000000000000000
(.stop 127 t24201 t24103)
(.left false 562500000000000000000000000
(.stop 95 t24209 t24103)
(.stop 95 t24210 t24103)))
(.left true 402519531250000000000000000
(.stop 159 t24201 t24104)
(.left false 562500000000000000000000000
(.stop 95 t24209 t24104)
(.stop 127 t24210 t24104)))))
(.right false 471875000000000000000000000
(.left true 309453125000000000000000000
(.stop 127 t24204 t24103)
(.left true 402519531250000000000000000
(.stop 127 t24205 t24103)
(.left false 687500000000000000000000000
(.stop 127 t24213 t24103)
(.stop 127 t24214 t24103))))
(.left true 309453125000000000000000000
(.stop 127 t24204 t24104)
(.left true 402519531250000000000000000
(.stop 159 t24205 t24104)
(.left false 687500000000000000000000000
(.stop 127 t24213 t24104)
(.stop 127 t24214 t24104))))))
(.left false 625000000000000000000000000
(.left true 309453125000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t24198 t24109)
(.stop 127 t24198 t24110))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t24507 t24109)
(.stop 127 t24508 t24109))
(.left false 562500000000000000000000000
(.stop 127 t24507 t24110)
(.stop 127 t24508 t24110)))
(.right false 660625000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t24209 t24109)
(.stop 159 t24210 t24109))
(.left false 562500000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t24217 t24110)
(.stop 95 t24218 t24110))
(.left true 463012695312500000000000000
(.stop 95 t24509 t24110)
(.stop 127 t24510 t24110))))))
(.left true 309453125000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t24204 t24109)
(.stop 127 t24204 t24110))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.stop 159 t24205 t24109)
(.stop 159 t24205 t24110))
(.right false 660625000000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t24213 t24109)
(.stop 159 t24214 t24109))
(.left false 687500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t24511 t24110)
(.stop 127 t24512 t24110))
(.stop 191 t24214 t24110)))))))
(.left true 905078125000000000000000000
(.right false 566250000000000000000000000
(.left false 625000000000000000000000000
(.left true 700332031250000000000000000
(.right false 471875000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t24223 t24103)
(.stop 95 t24224 t24103))
(.left false 562500000000000000000000000
(.stop 95 t24223 t24104)
(.stop 159 t24224 t24104)))
(.right false 471875000000000000000000000
(.left false 562500000000000000000000000
(.stop 63 t24225 t24103)
(.stop 95 t24226 t24103))
(.left false 562500000000000000000000000
(.stop 63 t24225 t24104)
(.stop 127 t24226 t24104))))
(.left true 700332031250000000000000000
(.right false 471875000000000000000000000
(.left false 687500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t24253 t24103)
(.stop 95 t24254 t24103))
(.left true 611918945312500000000000000
(.stop 95 t24232 t24103)
(.stop 95 t24233 t24103)))
(.left false 687500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t24253 t24104)
(.stop 95 t24254 t24104))
(.left true 611918945312500000000000000
(.stop 95 t24232 t24104)
(.stop 127 t24233 t24104))))
(.right false 471875000000000000000000000
(.left false 687500000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t24236 t24103)
(.stop 63 t24237 t24103))
(.left true 798051757812500000000000000
(.stop 95 t24234 t24103)
(.stop 95 t24235 t24103)))
(.left false 687500000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t24236 t24104)
(.stop 63 t24237 t24104))
(.left true 798051757812500000000000000
(.stop 95 t24234 t24104)
(.stop 95 t24235 t24104))))))
(.left false 625000000000000000000000000
(.left true 700332031250000000000000000
(.left false 562500000000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t24223 t24109)
(.left true 611918945312500000000000000
(.stop 95 t24249 t24110)
(.stop 95 t24250 t24110)))
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t24245 t24109)
(.stop 95 t24246 t24109))
(.left true 611918945312500000000000000
(.stop 127 t24245 t24110)
(.stop 127 t24246 t24110))))
(.left false 562500000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t24225 t24109)
(.left true 798051757812500000000000000
(.stop 95 t24251 t24110)
(.stop 63 t24252 t24110)))
(.right false 660625000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t24247 t24109)
(.stop 63 t24248 t24109))
(.left true 798051757812500000000000000
(.stop 95 t24247 t24110)
(.stop 95 t24248 t24110)))))
(.left true 700332031250000000000000000
(.right false 660625000000000000000000000
(.left false 687500000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t24253 t24109)
(.stop 127 t24254 t24109))
(.left true 611918945312500000000000000
(.stop 127 t24232 t24109)
(.stop 159 t24233 t24109)))
(.left false 687500000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t24253 t24110)
(.stop 159 t24254 t24110))
(.left true 611918945312500000000000000
(.stop 127 t24232 t24110)
(.stop 191 t24233 t24110))))
(.left false 687500000000000000000000000
(.right false 660625000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t24236 t24109)
(.stop 95 t24237 t24109))
(.left true 798051757812500000000000000
(.stop 127 t24236 t24110)
(.stop 95 t24237 t24110)))
(.right false 660625000000000000000000000
(.left true 798051757812500000000000000
(.stop 127 t24234 t24109)
(.stop 127 t24235 t24109))
(.left true 798051757812500000000000000
(.stop 191 t24234 t24110)
(.stop 159 t24235 t24110)))))))
(.left false 625000000000000000000000000
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.left false 562500000000000000000000000
(.stop 47 t24239 t24102)
(.stop 63 t24240 t24102))
(.stop 47 t24241 t24102))
(.left true 1147050781250000000000000000
(.left false 562500000000000000000000000
(.stop 63 t24239 t24105)
(.left true 1021411132812500000000000000
(.stop 63 t24259 t24105)
(.stop 47 t24260 t24105)))
(.stop 47 t24241 t24105)))
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.left false 687500000000000000000000000
(.right false 471875000000000000000000000
(.stop 63 t24242 t24103)
(.stop 63 t24242 t24104))
(.right false 471875000000000000000000000
(.stop 95 t24243 t24103)
(.stop 127 t24243 t24104)))
(.stop 63 t24244 t24102))
(.left true 1147050781250000000000000000
(.left false 687500000000000000000000000
(.left true 1021411132812500000000000000
(.stop 95 t24263 t24105)
(.stop 47 t24264 t24105))
(.left true 1021411132812500000000000000
(.right false 660625000000000000000000000
(.stop 63 t24265 t24109)
(.stop 95 t24265 t24110))
(.stop 63 t24266 t24105)))
(.stop 95 t24244 t24105)))))))
(.right false 377500000000000000000000000
(.left true 532812500000000000000000000
(.right false 188750000000000000000000000
(.left false 875000000000000000000000000
(.right false 94375000000000000000000000
(.left true 309453125000000000000000000
(.stop 63 t24269 t24111)
(.left true 402519531250000000000000000
(.stop 63 t24270 t24111)
(.stop 95 t24271 t24111)))
(.left true 309453125000000000000000000
(.stop 95 t24269 t24112)
(.left true 402519531250000000000000000
(.stop 95 t24270 t24112)
(.left false 812500000000000000000000000
(.stop 95 t24272 t24112)
(.stop 95 t24273 t24112)))))
(.right false 94375000000000000000000000
(.left true 309453125000000000000000000
(.stop 63 t24274 t24111)
(.left true 402519531250000000000000000
(.stop 95 t24275 t24111)
(.left false 937500000000000000000000000
(.stop 95 t24276 t24111)
(.stop 95 t24277 t24111))))
(.left true 309453125000000000000000000
(.stop 95 t24274 t24112)
(.left true 402519531250000000000000000
(.stop 95 t24275 t24112)
(.left false 937500000000000000000000000
(.right false 141562500000000000000000000
(.stop 95 t24276 t24513)
(.stop 95 t24276 t24514))
(.right false 141562500000000000000000000
(.stop 95 t24277 t24513)
(.stop 95 t24277 t24514)))))))
(.right false 283125000000000000000000000
(.left false 875000000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t24269 t24100)
(.left true 402519531250000000000000000
(.right false 235937500000000000000000000
(.stop 95 t24270 t24515)
(.stop 95 t24270 t24516))
(.right false 235937500000000000000000000
(.stop 159 t24271 t24515)
(.left false 812500000000000000000000000
(.stop 95 t24272 t24516)
(.stop 95 t24273 t24516)))))
(.left true 309453125000000000000000000
(.stop 95 t24274 t24100)
(.left true 402519531250000000000000000
(.right false 235937500000000000000000000
(.stop 95 t24275 t24515)
(.stop 95 t24275 t24516))
(.right false 235937500000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t24276 t24515)
(.stop 95 t24277 t24515))
(.left false 937500000000000000000000000
(.stop 95 t24276 t24516)
(.stop 127 t24277 t24516))))))
(.left false 875000000000000000000000000
(.left true 309453125000000000000000000
(.stop 127 t24269 t24101)
(.left true 402519531250000000000000000
(.right false 330312500000000000000000000
(.stop 95 t24270 t24517)
(.stop 95 t24270 t24518))
(.left false 812500000000000000000000000
(.stop 159 t24272 t24101)
(.right false 330312500000000000000000000
(.stop 95 t24273 t24517)
(.stop 127 t24273 t24518)))))
(.left true 309453125000000000000000000
(.stop 127 t24274 t24101)
(.left true 402519531250000000000000000
(.right false 330312500000000000000000000
(.stop 95 t24275 t24517)
(.stop 127 t24275 t24518))
(.right false 330312500000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t24276 t24517)
(.stop 127 t24277 t24517))
(.left false 937500000000000000000000000
(.stop 127 t24276 t24518)
(.stop 127 t24277 t24518))))))))
(.left true 905078125000000000000000000
(.left false 875000000000000000000000000
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.right false 94375000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t24281 t24111)
(.left true 611918945312500000000000000
(.stop 63 t24282 t24111)
(.stop 95 t24283 t24111)))
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t24284 t24112)
(.stop 95 t24285 t24112))
(.left true 611918945312500000000000000
(.stop 95 t24282 t24112)
(.stop 127 t24283 t24112))))
(.left false 812500000000000000000000000
(.right false 94375000000000000000000000
(.stop 95 t24288 t24111)
(.left true 798051757812500000000000000
(.stop 63 t24289 t24112)
(.stop 63 t24290 t24112)))
(.right false 94375000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t24291 t24111)
(.stop 95 t24292 t24111))
(.left true 798051757812500000000000000
(.stop 127 t24291 t24112)
(.stop 95 t24292 t24112)))))
(.right false 283125000000000000000000000
(.left true 700332031250000000000000000
(.left false 812500000000000000000000000
(.right false 235937500000000000000000000
(.stop 95 t24281 t24515)
(.stop 127 t24281 t24516))
(.right false 235937500000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t24282 t24515)
(.stop 95 t24283 t24515))
(.left true 611918945312500000000000000
(.stop 95 t24282 t24516)
(.stop 95 t24283 t24516))))
(.left false 812500000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t24289 t24100)
(.stop 95 t24290 t24100))
(.left true 798051757812500000000000000
(.right false 235937500000000000000000000
(.stop 95 t24291 t24515)
(.stop 95 t24291 t24516))
(.right false 235937500000000000000000000
(.stop 95 t24292 t24515)
(.stop 95 t24292 t24516)))))
(.left true 700332031250000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t24284 t24101)
(.stop 127 t24285 t24101))
(.left true 611918945312500000000000000
(.stop 127 t24282 t24101)
(.right false 330312500000000000000000000
(.stop 95 t24283 t24517)
(.stop 95 t24283 t24518))))
(.left false 812500000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t24289 t24101)
(.stop 95 t24290 t24101))
(.left true 798051757812500000000000000
(.right false 330312500000000000000000000
(.stop 95 t24291 t24517)
(.stop 127 t24291 t24518))
(.right false 330312500000000000000000000
(.stop 95 t24292 t24517)
(.stop 95 t24292 t24518)))))))
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.right false 94375000000000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t24303 t24111)
(.right false 47187500000000000000000000
(.stop 95 t24304 t24519)
(.stop 95 t24304 t24520)))
(.left true 611918945312500000000000000
(.stop 95 t24307 t24111)
(.right false 47187500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t24308 t24519)
(.left true 654962158203125000000000000
(.stop 95 t24310 t24519)
(.stop 95 t24311 t24519)))
(.left false 968750000000000000000000000
(.stop 95 t24308 t24520)
(.left true 654962158203125000000000000
(.stop 95 t24310 t24520)
(.stop 95 t24311 t24520))))))
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t24303 t24112)
(.right false 141562500000000000000000000
(.stop 95 t24304 t24513)
(.stop 127 t24304 t24514)))
(.left true 611918945312500000000000000
(.right false 141562500000000000000000000
(.stop 95 t24307 t24513)
(.stop 95 t24307 t24514))
(.right false 141562500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t24308 t24513)
(.left true 654962158203125000000000000
(.stop 95 t24310 t24513)
(.stop 95 t24311 t24513)))
(.left false 968750000000000000000000000
(.stop 95 t24308 t24514)
(.left true 654962158203125000000000000
(.stop 95 t24310 t24514)
(.stop 95 t24311 t24514)))))))
(.left false 937500000000000000000000000
(.right false 94375000000000000000000000
(.left true 798051757812500000000000000
(.right false 47187500000000000000000000
(.left false 906250000000000000000000000
(.stop 63 t24318 t24519)
(.stop 95 t24319 t24519))
(.left false 906250000000000000000000000
(.stop 95 t24318 t24520)
(.stop 95 t24319 t24520)))
(.left false 906250000000000000000000000
(.stop 95 t24320 t24111)
(.right false 47187500000000000000000000
(.stop 95 t24323 t24519)
(.stop 95 t24323 t24520))))
(.left true 798051757812500000000000000
(.right false 141562500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t24318 t24513)
(.stop 95 t24319 t24513))
(.left false 906250000000000000000000000
(.stop 95 t24318 t24514)
(.stop 95 t24319 t24514)))
(.right false 141562500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t24320 t24513)
(.stop 95 t24323 t24513))
(.left false 906250000000000000000000000
(.stop 95 t24320 t24514)
(.stop 95 t24323 t24514)))))
(.right false 94375000000000000000000000
(.left true 798051757812500000000000000
(.right false 47187500000000000000000000
(.left false 968750000000000000000000000
(.left true 748028564453125000000000000
(.stop 95 t24324 t24519)
(.stop 95 t24325 t24519))
(.left true 748028564453125000000000000
(.right true 247500000000000000000000000
(.stop 95 t24326 t24521)
(.stop 95 t24326 t24522))
(.right true 247500000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t24327 t24521)
(.right false 23593750000000000000000000
(.stop 95 t24332 t24523)
(.stop 95 t24332 t24524)))
(.stop 95 t24346 t24522))))
(.left false 968750000000000000000000000
(.left true 748028564453125000000000000
(.stop 95 t24324 t24520)
(.stop 95 t24325 t24520))
(.left true 748028564453125000000000000
(.right true 247500000000000000000000000
(.stop 127 t24326 t24525)
(.stop 95 t24326 t24526))
(.right true 247500000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t24327 t24525)
(.right false 70781250000000000000000000
(.stop 127 t24332 t24527)
(.stop 127 t24332 t24528)))
(.stop 95 t24346 t24526)))))
(.left false 968750000000000000000000000
(.right false 47187500000000000000000000
(.left true 850401611328125000000000000
(.stop 95 t24335 t24519)
(.stop 95 t24336 t24519))
(.left true 850401611328125000000000000
(.stop 95 t24335 t24520)
(.stop 95 t24336 t24520)))
(.right false 47187500000000000000000000
(.left true 850401611328125000000000000
(.right true 247500000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t24337 t24521)
(.left true 823935852050781250000000000
(.stop 95 t24338 t24521)
(.stop 95 t24339 t24521)))
(.stop 95 t24358 t24522))
(.left false 984375000000000000000000000
(.stop 95 t24340 t24519)
(.right true 247500000000000000000000000
(.stop 127 t24351 t24521)
(.stop 63 t24351 t24522))))
(.left true 850401611328125000000000000
(.right true 247500000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t24337 t24525)
(.right false 70781250000000000000000000
(.stop 127 t24350 t24527)
(.stop 127 t24350 t24528)))
(.stop 95 t24358 t24526))
(.right true 247500000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t24340 t24525)
(.left true 877449035644531250000000000
(.stop 95 t24341 t24525)
(.stop 95 t24342 t24525)))
(.stop 63 t24359 t24526))))))
(.left true 798051757812500000000000000
(.right false 141562500000000000000000000
(.left false 968750000000000000000000000
(.left true 748028564453125000000000000
(.stop 95 t24324 t24513)
(.stop 127 t24325 t24513))
(.left true 748028564453125000000000000
(.right true 247500000000000000000000000
(.right false 117968750000000000000000000
(.stop 95 t24326 t24529)
(.stop 95 t24326 t24530))
(.stop 95 t24326 t24531))
(.right true 247500000000000000000000000
(.right false 117968750000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t24327 t24529)
(.stop 127 t24332 t24529))
(.left false 984375000000000000000000000
(.stop 95 t24327 t24530)
(.stop 127 t24332 t24530)))
(.stop 95 t24346 t24531))))
(.left false 968750000000000000000000000
(.left true 748028564453125000000000000
(.stop 95 t24324 t24514)
(.stop 127 t24325 t24514))
(.left true 748028564453125000000000000
(.right true 247500000000000000000000000
(.stop 127 t24326 t24532)
(.stop 95 t24326 t24533))
(.right true 247500000000000000000000000
(.right false 165156250000000000000000000
(.stop 127 t24346 t24534)
(.stop 127 t24346 t24535))
(.stop 95 t24346 t24533)))))
(.right false 141562500000000000000000000
(.left false 968750000000000000000000000
(.left true 850401611328125000000000000
(.stop 95 t24335 t24513)
(.stop 95 t24336 t24513))
(.left true 850401611328125000000000000
(.right true 247500000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t24337 t24536)
(.right false 117968750000000000000000000
(.stop 127 t24350 t24529)
(.stop 127 t24350 t24530)))
(.stop 95 t24358 t24531))
(.right true 247500000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t24340 t24536)
(.right false 117968750000000000000000000
(.stop 95 t24351 t24529)
(.stop 95 t24351 t24530)))
(.stop 95 t24359 t24531))))
(.left false 968750000000000000000000000
(.left true 850401611328125000000000000
(.stop 127 t24335 t24514)
(.stop 95 t24336 t24514))
(.left true 850401611328125000000000000
(.right true 247500000000000000000000000
(.right false 165156250000000000000000000
(.stop 159 t24358 t24534)
(.stop 127 t24358 t24535))
(.stop 95 t24358 t24533))
(.right true 247500000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t24340 t24532)
(.stop 127 t24351 t24532))
(.stop 95 t24359 t24533)))))))))
(.right false 283125000000000000000000000
(.left true 700332031250000000000000000
(.left false 937500000000000000000000000
(.right false 235937500000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t24303 t24515)
(.stop 127 t24304 t24515))
(.left true 611918945312500000000000000
(.stop 95 t24303 t24516)
(.stop 127 t24304 t24516)))
(.right false 235937500000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t24307 t24515)
(.left false 968750000000000000000000000
(.stop 127 t24308 t24515)
(.stop 127 t24309 t24515)))
(.left true 611918945312500000000000000
(.stop 95 t24307 t24516)
(.stop 159 t24369 t24516))))
(.left false 937500000000000000000000000
(.left true 798051757812500000000000000
(.right false 235937500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t24318 t24515)
(.stop 127 t24319 t24515))
(.left false 906250000000000000000000000
(.stop 95 t24318 t24516)
(.stop 127 t24319 t24516)))
(.right false 235937500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t24320 t24515)
(.stop 127 t24323 t24515))
(.left false 906250000000000000000000000
(.stop 95 t24320 t24516)
(.stop 127 t24323 t24516))))
(.left true 798051757812500000000000000
(.right false 235937500000000000000000000
(.left false 968750000000000000000000000
(.left true 748028564453125000000000000
(.stop 95 t24324 t24515)
(.stop 127 t24325 t24515))
(.left true 748028564453125000000000000
(.stop 159 t24326 t24515)
(.right true 247500000000000000000000000
(.stop 127 t24346 t24537)
(.stop 95 t24346 t24538))))
(.left false 968750000000000000000000000
(.left true 748028564453125000000000000
(.stop 95 t24324 t24516)
(.stop 127 t24325 t24516))
(.left true 748028564453125000000000000
(.stop 127 t24326 t24516)
(.stop 127 t24346 t24516))))
(.right false 235937500000000000000000000
(.left false 968750000000000000000000000
(.left true 850401611328125000000000000
(.stop 127 t24335 t24515)
(.stop 95 t24336 t24515))
(.left true 850401611328125000000000000
(.right true 247500000000000000000000000
(.stop 127 t24358 t24537)
(.stop 95 t24358 t24538))
(.right true 247500000000000000000000000
(.stop 127 t24359 t24537)
(.stop 95 t24359 t24538))))
(.left false 968750000000000000000000000
(.left true 850401611328125000000000000
(.stop 95 t24335 t24516)
(.stop 95 t24336 t24516))
(.left true 850401611328125000000000000
(.stop 127 t24358 t24516)
(.stop 127 t24359 t24516)))))))
(.left true 700332031250000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t24303 t24101)
(.right false 330312500000000000000000000
(.stop 127 t24304 t24517)
(.stop 127 t24304 t24518)))
(.right false 330312500000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t24307 t24517)
(.stop 127 t24369 t24517))
(.left true 611918945312500000000000000
(.stop 95 t24307 t24518)
(.stop 127 t24369 t24518))))
(.left false 937500000000000000000000000
(.left true 798051757812500000000000000
(.right false 330312500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t24318 t24517)
(.stop 127 t24319 t24517))
(.stop 159 t24414 t24518))
(.right false 330312500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t24320 t24517)
(.stop 127 t24323 t24517))
(.stop 191 t24539 t24518)))
(.left true 798051757812500000000000000
(.right false 330312500000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t24360 t24517)
(.stop 191 t24376 t24517))
(.left false 968750000000000000000000000
(.stop 127 t24360 t24518)
(.stop 127 t24376 t24518)))
(.right false 330312500000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t24418 t24517)
(.stop 191 t24419 t24517))
(.left false 968750000000000000000000000
(.stop 127 t24418 t24518)
(.stop 127 t24419 t24518)))))))))
(.left false 875000000000000000000000000
(.left true 1147050781250000000000000000
(.right false 188750000000000000000000000
(.left false 812500000000000000000000000
(.left true 1021411132812500000000000000
(.stop 63 t24383 t24099)
(.stop 47 t24384 t24099))
(.left true 1021411132812500000000000000
(.right false 94375000000000000000000000
(.stop 63 t24385 t24111)
(.stop 63 t24385 t24112))
(.stop 63 t24386 t24099)))
(.right false 283125000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t24540 t24100)
(.left true 1021411132812500000000000000
(.stop 95 t24385 t24100)
(.stop 63 t24386 t24100)))
(.left false 812500000000000000000000000
(.left true 1021411132812500000000000000
(.stop 63 t24383 t24101)
(.stop 47 t24384 t24101))
(.left true 1021411132812500000000000000
(.stop 95 t24385 t24101)
(.stop 63 t24386 t24101)))))
(.right false 188750000000000000000000000
(.left false 812500000000000000000000000
(.stop 47 t24387 t24099)
(.stop 47 t24388 t24099))
(.left false 812500000000000000000000000
(.stop 47 t24387 t24493)
(.stop 63 t24388 t24493))))
(.right false 188750000000000000000000000
(.left true 1147050781250000000000000000
(.left false 937500000000000000000000000
(.left true 1021411132812500000000000000
(.right false 94375000000000000000000000
(.left false 906250000000000000000000000
(.stop 63 t24390 t24111)
(.stop 95 t24391 t24111))
(.left false 906250000000000000000000000
(.stop 63 t24390 t24112)
(.stop 95 t24391 t24112)))
(.stop 127 t24392 t24099))
(.right false 94375000000000000000000000
(.left true 1021411132812500000000000000
(.left false 968750000000000000000000000
(.left true 962081298828125000000000000
(.stop 95 t24393 t24111)
(.stop 63 t24394 t24111))
(.left true 962081298828125000000000000
(.right false 47187500000000000000000000
(.stop 95 t24395 t24519)
(.stop 95 t24395 t24520))
(.stop 95 t24396 t24111)))
(.left false 968750000000000000000000000
(.stop 63 t24398 t24111)
(.stop 63 t24399 t24111)))
(.left true 1021411132812500000000000000
(.left false 968750000000000000000000000
(.right false 141562500000000000000000000
(.stop 95 t24400 t24513)
(.stop 95 t24400 t24514))
(.right false 141562500000000000000000000
(.left true 962081298828125000000000000
(.stop 127 t24395 t24513)
(.stop 95 t24396 t24513))
(.left true 962081298828125000000000000
(.stop 95 t24395 t24514)
(.stop 95 t24396 t24514))))
(.left false 968750000000000000000000000
(.stop 63 t24398 t24112)
(.stop 95 t24399 t24112)))))
(.left false 937500000000000000000000000
(.stop 63 t24401 t24099)
(.left true 1281997070312500000000000000
(.stop 63 t24402 t24099)
(.stop 47 t24403 t24099))))
(.left true 1147050781250000000000000000
(.right false 283125000000000000000000000
(.left false 937500000000000000000000000
(.left true 1021411132812500000000000000
(.right false 235937500000000000000000000
(.stop 95 t24389 t24515)
(.stop 95 t24389 t24516))
(.stop 63 t24392 t24100))
(.left true 1021411132812500000000000000
(.right false 235937500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t24400 t24515)
(.left true 962081298828125000000000000
(.stop 95 t24395 t24515)
(.stop 95 t24396 t24515)))
(.left false 968750000000000000000000000
(.stop 95 t24400 t24516)
(.left true 962081298828125000000000000
(.stop 95 t24395 t24516)
(.stop 95 t24396 t24516))))
(.left false 968750000000000000000000000
(.stop 63 t24398 t24100)
(.stop 95 t24399 t24100))))
(.left false 937500000000000000000000000
(.left true 1021411132812500000000000000
(.right false 330312500000000000000000000
(.stop 95 t24389 t24517)
(.stop 127 t24389 t24518))
(.stop 95 t24392 t24101))
(.left true 1021411132812500000000000000
(.right false 330312500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t24400 t24517)
(.stop 127 t24466 t24517))
(.left false 968750000000000000000000000
(.stop 95 t24400 t24518)
(.stop 127 t24466 t24518)))
(.stop 127 t24397 t24101))))
(.left false 937500000000000000000000000
(.right false 283125000000000000000000000
(.stop 63 t24401 t24100)
(.stop 63 t24401 t24101))
(.right false 283125000000000000000000000
(.left true 1281997070312500000000000000
(.stop 63 t24402 t24100)
(.stop 47 t24403 t24100))
(.stop 127 t24541 t24101))))))))
(.left true 532812500000000000000000000
(.right false 566250000000000000000000000
(.left false 875000000000000000000000000
(.right false 471875000000000000000000000
(.left true 309453125000000000000000000
(.stop 127 t24269 t24103)
(.left true 402519531250000000000000000
(.stop 159 t24270 t24103)
(.left false 812500000000000000000000000
(.stop 159 t24272 t24103)
(.stop 159 t24273 t24103))))
(.left true 309453125000000000000000000
(.stop 127 t24269 t24104)
(.left true 402519531250000000000000000
(.stop 159 t24270 t24104)
(.left false 812500000000000000000000000
(.stop 159 t24272 t24104)
(.stop 159 t24273 t24104)))))
(.right false 471875000000000000000000000
(.left true 309453125000000000000000000
(.stop 127 t24274 t24103)
(.left true 402519531250000000000000000
(.stop 191 t24275 t24103)
(.left false 937500000000000000000000000
(.stop 191 t24276 t24103)
(.stop 191 t24277 t24103))))
(.left true 309453125000000000000000000
(.stop 127 t24274 t24104)
(.left true 402519531250000000000000000
(.stop 127 t24275 t24104)
(.left false 937500000000000000000000000
(.stop 159 t24276 t24104)
(.stop 127 t24277 t24104))))))
(.left false 875000000000000000000000000
(.left true 309453125000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t24269 t24109)
(.stop 127 t24269 t24110))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.stop 127 t24270 t24109)
(.stop 127 t24270 t24110))
(.right false 660625000000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t24272 t24109)
(.stop 159 t24273 t24109))
(.left false 812500000000000000000000000
(.stop 159 t24272 t24110)
(.stop 127 t24273 t24110)))))
(.left true 309453125000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t24274 t24109)
(.stop 95 t24274 t24110))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.stop 127 t24275 t24109)
(.stop 127 t24275 t24110))
(.right false 660625000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t24276 t24109)
(.stop 127 t24277 t24109))
(.stop 191 t24280 t24110))))))
(.left true 905078125000000000000000000
(.right false 566250000000000000000000000
(.left false 875000000000000000000000000
(.left true 700332031250000000000000000
(.right false 471875000000000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t24284 t24103)
(.stop 127 t24285 t24103))
(.left true 611918945312500000000000000
(.stop 127 t24282 t24103)
(.stop 159 t24283 t24103)))
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t24284 t24104)
(.stop 159 t24285 t24104))
(.left true 611918945312500000000000000
(.stop 127 t24282 t24104)
(.stop 159 t24283 t24104))))
(.right false 471875000000000000000000000
(.left false 812500000000000000000000000
(.left true 798051757812500000000000000
(.stop 127 t24289 t24103)
(.stop 95 t24290 t24103))
(.left true 798051757812500000000000000
(.right false 424687500000000000000000000
(.stop 127 t24291 t24542)
(.stop 127 t24291 t24543))
(.right false 424687500000000000000000000
(.stop 127 t24292 t24542)
(.stop 127 t24292 t24543))))
(.left false 812500000000000000000000000
(.left true 798051757812500000000000000
(.stop 159 t24289 t24104)
(.stop 127 t24290 t24104))
(.left true 798051757812500000000000000
(.right false 519062500000000000000000000
(.stop 127 t24291 t24544)
(.stop 159 t24291 t24545))
(.left false 843750000000000000000000000
(.stop 127 t24295 t24104)
(.stop 127 t24296 t24104))))))
(.left true 700332031250000000000000000
(.right false 471875000000000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t24303 t24103)
(.right false 424687500000000000000000000
(.stop 127 t24304 t24542)
(.stop 127 t24304 t24543)))
(.left true 611918945312500000000000000
(.stop 127 t24307 t24103)
(.right false 424687500000000000000000000
(.stop 127 t24369 t24542)
(.stop 127 t24369 t24543))))
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t24303 t24104)
(.stop 191 t24304 t24104))
(.left true 611918945312500000000000000
(.stop 127 t24307 t24104)
(.stop 159 t24369 t24104))))
(.right false 471875000000000000000000000
(.left false 937500000000000000000000000
(.left true 798051757812500000000000000
(.right false 424687500000000000000000000
(.stop 159 t24414 t24542)
(.stop 159 t24414 t24543))
(.right false 424687500000000000000000000
(.stop 159 t24539 t24542)
(.stop 159 t24539 t24543)))
(.left true 798051757812500000000000000
(.right false 424687500000000000000000000
(.stop 255 t24417 t24542)
(.stop 191 t24417 t24543))
(.right false 424687500000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t24418 t24542)
(.stop 127 t24419 t24542))
(.stop 255 t24546 t24543))))
(.left false 937500000000000000000000000
(.left true 798051757812500000000000000
(.right false 519062500000000000000000000
(.stop 159 t24414 t24544)
(.stop 191 t24414 t24545))
(.left false 906250000000000000000000000
(.stop 159 t24320 t24104)
(.stop 159 t24323 t24104)))
(.left true 798051757812500000000000000
(.right false 519062500000000000000000000
(.stop 191 t24417 t24544)
(.stop 191 t24417 t24545))
(.left false 968750000000000000000000000
(.stop 191 t24418 t24104)
(.stop 255 t24419 t24104)))))))
(.left false 875000000000000000000000000
(.left true 700332031250000000000000000
(.right false 660625000000000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t24284 t24109)
(.stop 191 t24285 t24109))
(.left true 611918945312500000000000000
(.stop 127 t24282 t24109)
(.stop 191 t24283 t24109)))
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t24284 t24110)
(.stop 255 t24285 t24110))
(.left true 611918945312500000000000000
(.stop 127 t24282 t24110)
(.stop 255 t24283 t24110))))
(.left false 812500000000000000000000000
(.right false 660625000000000000000000000
(.left true 798051757812500000000000000
(.stop 191 t24289 t24109)
(.stop 159 t24290 t24109))
(.left true 798051757812500000000000000
(.stop 319 t24289 t24110)
(.stop 191 t24290 t24110)))
(.right false 660625000000000000000000000
(.left true 798051757812500000000000000
(.left true 748028564453125000000000000
(.stop 159 t24436 t24109)
(.stop 159 t24437 t24109))
(.stop 255 t24292 t24109))
(.left true 798051757812500000000000000
(.left true 748028564453125000000000000
(.stop 191 t24436 t24110)
(.stop 191 t24437 t24110))
(.left true 850401611328125000000000000
(.stop 159 t24547 t24110)
(.stop 127 t24548 t24110))))))
(.left true 700332031250000000000000000
(.right false 660625000000000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t24303 t24109)
(.stop 191 t24304 t24109))
(.left true 611918945312500000000000000
(.stop 127 t24307 t24109)
(.stop 159 t24369 t24109)))
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t24303 t24110)
(.stop 191 t24304 t24110))
(.left true 611918945312500000000000000
(.stop 127 t24307 t24110)
(.stop 159 t24369 t24110))))
(.left false 937500000000000000000000000
(.right false 660625000000000000000000000
(.left true 798051757812500000000000000
(.left true 748028564453125000000000000
(.stop 159 t24420 t24109)
(.stop 191 t24421 t24109))
(.left true 850401611328125000000000000
(.stop 159 t24442 t24109)
(.stop 159 t24443 t24109)))
(.left true 798051757812500000000000000
(.left true 748028564453125000000000000
(.stop 191 t24420 t24110)
(.stop 191 t24421 t24110))
(.left true 850401611328125000000000000
(.stop 191 t24442 t24110)
(.stop 159 t24443 t24110))))
(.right false 660625000000000000000000000
(.left true 798051757812500000000000000
(.left true 748028564453125000000000000
(.stop 159 t24444 t24109)
(.stop 191 t24445 t24109))
(.left false 968750000000000000000000000
(.stop 159 t24418 t24109)
(.stop 191 t24419 t24109)))
(.left true 798051757812500000000000000
(.left true 748028564453125000000000000
(.stop 159 t24444 t24110)
(.stop 191 t24445 t24110))
(.left true 850401611328125000000000000
(.stop 191 t24448 t24110)
(.stop 191 t24449 t24110))))))))
(.left false 875000000000000000000000000
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.left false 812500000000000000000000000
(.right false 471875000000000000000000000
(.left true 1021411132812500000000000000
(.stop 63 t24383 t24103)
(.stop 47 t24384 t24103))
(.left true 1021411132812500000000000000
(.stop 95 t24383 t24104)
(.stop 63 t24384 t24104)))
(.right false 471875000000000000000000000
(.left true 1021411132812500000000000000
(.stop 95 t24385 t24103)
(.stop 63 t24386 t24103))
(.left true 1021411132812500000000000000
(.stop 127 t24385 t24104)
(.stop 63 t24386 t24104))))
(.left false 812500000000000000000000000
(.stop 47 t24387 t24102)
(.stop 63 t24388 t24102)))
(.left true 1147050781250000000000000000
(.left false 812500000000000000000000000
(.left true 1021411132812500000000000000
(.right false 660625000000000000000000000
(.stop 95 t24383 t24109)
(.stop 95 t24383 t24110))
(.stop 95 t24384 t24105))
(.left true 1021411132812500000000000000
(.right false 660625000000000000000000000
(.stop 127 t24385 t24109)
(.stop 127 t24385 t24110))
(.stop 127 t24386 t24105)))
(.left false 812500000000000000000000000
(.stop 63 t24387 t24105)
(.stop 63 t24388 t24105))))
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.left false 937500000000000000000000000
(.right false 471875000000000000000000000
(.left true 1021411132812500000000000000
(.left false 906250000000000000000000000
(.stop 95 t24390 t24103)
(.stop 127 t24391 t24103))
(.stop 95 t24392 t24103))
(.left true 1021411132812500000000000000
(.left false 906250000000000000000000000
(.stop 95 t24390 t24104)
(.stop 127 t24391 t24104))
(.stop 95 t24392 t24104)))
(.right false 471875000000000000000000000
(.left true 1021411132812500000000000000
(.left false 968750000000000000000000000
(.stop 159 t24400 t24103)
(.right false 424687500000000000000000000
(.stop 127 t24466 t24542)
(.stop 127 t24466 t24543)))
(.stop 127 t24397 t24103))
(.left true 1021411132812500000000000000
(.left false 968750000000000000000000000
(.stop 127 t24400 t24104)
(.stop 159 t24466 t24104))
(.stop 95 t24397 t24104))))
(.left false 937500000000000000000000000
(.left true 1281997070312500000000000000
(.stop 63 t24404 t24102)
(.stop 47 t24405 t24102))
(.left true 1281997070312500000000000000
(.right false 471875000000000000000000000
(.stop 63 t24402 t24103)
(.stop 63 t24402 t24104))
(.stop 47 t24403 t24102))))
(.left true 1147050781250000000000000000
(.left false 937500000000000000000000000
(.left true 1021411132812500000000000000
(.right false 660625000000000000000000000
(.stop 191 t24389 t24109)
(.stop 191 t24389 t24110))
(.right false 660625000000000000000000000
(.stop 95 t24392 t24109)
(.stop 95 t24392 t24110)))
(.left true 1021411132812500000000000000
(.right false 660625000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t24400 t24109)
(.stop 159 t24466 t24109))
(.stop 255 t24467 t24110))
(.right false 660625000000000000000000000
(.stop 95 t24397 t24109)
(.stop 95 t24397 t24110))))
(.left false 937500000000000000000000000
(.left true 1281997070312500000000000000
(.stop 63 t24404 t24105)
(.stop 47 t24405 t24105))
(.left true 1281997070312500000000000000
(.stop 95 t24402 t24105)
(.stop 47 t24403 t24105))))))))))
(.left false 750000000000000000000000000
(.left true 2915312500000000000000000000
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.left false 625000000000000000000000000
(.stop 47 t24468 t24494)
(.left true 1742675781250000000000000000
(.stop 31 t24471 t24494)
(.stop 23 t24472 t24494)))
(.left false 625000000000000000000000000
(.left true 1742675781250000000000000000
(.stop 31 t24469 t24504)
(.stop 23 t24470 t24504))
(.left true 1742675781250000000000000000
(.stop 47 t24471 t24504)
(.stop 23 t24472 t24504))))
(.left false 625000000000000000000000000
(.right false 377500000000000000000000000
(.stop 23 t24473 t24494)
(.stop 23 t24473 t24504))
(.right false 377500000000000000000000000
(.stop 23 t24474 t24494)
(.stop 23 t24474 t24504))))
(.left true 3883203125000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t24475 t24506)
(.stop 23 t24476 t24506))
(.left false 625000000000000000000000000
(.stop 15 t24477 t24506)
(.stop 15 t24478 t24506))))
(.left true 2915312500000000000000000000
(.left true 2096328125000000000000000000
(.left false 875000000000000000000000000
(.right false 377500000000000000000000000
(.left true 1742675781250000000000000000
(.stop 47 t24479 t24494)
(.stop 31 t24480 t24494))
(.left true 1742675781250000000000000000
(.right false 566250000000000000000000000
(.stop 47 t24479 t24102)
(.stop 47 t24479 t24105))
(.stop 31 t24480 t24504)))
(.right false 377500000000000000000000000
(.left true 1742675781250000000000000000
(.left false 937500000000000000000000000
(.stop 47 t24481 t24494)
(.right false 188750000000000000000000000
(.stop 47 t24482 t24099)
(.stop 47 t24482 t24493)))
(.stop 31 t24483 t24494))
(.left true 1742675781250000000000000000
(.right false 566250000000000000000000000
(.stop 95 t24549 t24102)
(.stop 63 t24549 t24105))
(.stop 47 t24483 t24504))))
(.left false 875000000000000000000000000
(.right false 377500000000000000000000000
(.stop 31 t24484 t24494)
(.stop 31 t24484 t24504))
(.right false 377500000000000000000000000
(.left true 2487207031250000000000000000
(.stop 23 t24485 t24494)
(.stop 23 t24486 t24494))
(.left true 2487207031250000000000000000
(.stop 23 t24485 t24504)
(.stop 23 t24486 t24504)))))
(.left false 875000000000000000000000000
(.left true 3883203125000000000000000000
(.stop 31 t24487 t24506)
(.stop 15 t24488 t24506))
(.left true 3883203125000000000000000000
(.left true 3380644531250000000000000000
(.stop 23 t24489 t24506)
(.stop 15 t24490 t24506))
(.left true 4422988281250000000000000000
(.stop 15 t24491 t24506)
(.stop 15 t24492 t24506))))))))

theorem tree00_ok : Route.test 92 359 60097701386406 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ pairs) : Packed.Proved (valid_wide row.band) (valid_narrow row.band)
    (pairForm row h) 92 359 row.intermediate := by
  intro i j hi hj
  cases i <;> cases j
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y1_ok tree01_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y0_ok tree10_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y1_ok tree11_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R047
