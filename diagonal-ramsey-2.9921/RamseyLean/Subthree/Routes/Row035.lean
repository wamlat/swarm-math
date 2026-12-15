import Subthree.CheckedTree
import Subthree.Sides.Part220
import Subthree.Sides.Part221
import Subthree.Sides.Part222
import Subthree.Sides.Part223
import Subthree.Sides.Part224
import Subthree.Sides.Part225
import Subthree.Sides.Part226
import Subthree.Sides.Part227
import Subthree.Sides.Part228
import Subthree.Sides.Part229
import Subthree.Sides.Part230
import Subthree.Sides.Part231
import Subthree.Sides.Part232
import Subthree.Sides.Part233
import Subthree.Sides.Part234
import Subthree.Sides.Part235

/-! All 6432 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R035
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : PairRow := ⟨.b2,13,8,0,87356970,61472008613607⟩
theorem member : row ∈ pairs := by decide +kernel
def gx : Grid := ⟨260,92,0,0⟩
def gy : Grid := ⟨160,92,0,0⟩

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

def t17099 : Card gx false := ⟨Group220.side17099,Group220.side17099_sound⟩
def t17100 : Card gy true := ⟨Group220.side17100,Group220.side17100_sound⟩
def t17101 : Card gy true := ⟨Group220.side17101,Group220.side17101_sound⟩
def t17102 : Card gx false := ⟨Group220.side17102,Group220.side17102_sound⟩
def t17103 : Card gx false := ⟨Group220.side17103,Group220.side17103_sound⟩
def t17104 : Card gx false := ⟨Group220.side17104,Group220.side17104_sound⟩
def t17105 : Card gy true := ⟨Group220.side17105,Group220.side17105_sound⟩
def t17106 : Card gy true := ⟨Group220.side17106,Group220.side17106_sound⟩
def t17107 : Card gy true := ⟨Group220.side17107,Group220.side17107_sound⟩
def t17108 : Card gx false := ⟨Group220.side17108,Group220.side17108_sound⟩
def t17109 : Card gy true := ⟨Group220.side17109,Group220.side17109_sound⟩
def t17110 : Card gx false := ⟨Group220.side17110,Group220.side17110_sound⟩
def t17111 : Card gy true := ⟨Group220.side17111,Group220.side17111_sound⟩
def t17112 : Card gy true := ⟨Group220.side17112,Group220.side17112_sound⟩
def t17113 : Card gy true := ⟨Group220.side17113,Group220.side17113_sound⟩
def t17114 : Card gy true := ⟨Group220.side17114,Group220.side17114_sound⟩
def t17115 : Card gx false := ⟨Group220.side17115,Group220.side17115_sound⟩
def t17116 : Card gx false := ⟨Group220.side17116,Group220.side17116_sound⟩
def t17117 : Card gx false := ⟨Group220.side17117,Group220.side17117_sound⟩
def t17118 : Card gx false := ⟨Group220.side17118,Group220.side17118_sound⟩
def t17119 : Card gx false := ⟨Group220.side17119,Group220.side17119_sound⟩
def t17120 : Card gx false := ⟨Group220.side17120,Group220.side17120_sound⟩
def t17121 : Card gy true := ⟨Group221.side17121,Group221.side17121_sound⟩
def t17122 : Card gy true := ⟨Group221.side17122,Group221.side17122_sound⟩
def t17123 : Card gy true := ⟨Group221.side17123,Group221.side17123_sound⟩
def t17124 : Card gy true := ⟨Group221.side17124,Group221.side17124_sound⟩
def t17125 : Card gx false := ⟨Group221.side17125,Group221.side17125_sound⟩
def t17126 : Card gx false := ⟨Group221.side17126,Group221.side17126_sound⟩
def t17127 : Card gx false := ⟨Group221.side17127,Group221.side17127_sound⟩
def t17128 : Card gx false := ⟨Group221.side17128,Group221.side17128_sound⟩
def t17129 : Card gy true := ⟨Group221.side17129,Group221.side17129_sound⟩
def t17130 : Card gy true := ⟨Group221.side17130,Group221.side17130_sound⟩
def t17131 : Card gy true := ⟨Group221.side17131,Group221.side17131_sound⟩
def t17132 : Card gy true := ⟨Group221.side17132,Group221.side17132_sound⟩
def t17133 : Card gy true := ⟨Group221.side17133,Group221.side17133_sound⟩
def t17134 : Card gy true := ⟨Group221.side17134,Group221.side17134_sound⟩
def t17135 : Card gy true := ⟨Group221.side17135,Group221.side17135_sound⟩
def t17136 : Card gy true := ⟨Group221.side17136,Group221.side17136_sound⟩
def t17137 : Card gy true := ⟨Group221.side17137,Group221.side17137_sound⟩
def t17138 : Card gy true := ⟨Group221.side17138,Group221.side17138_sound⟩
def t17139 : Card gx false := ⟨Group221.side17139,Group221.side17139_sound⟩
def t17140 : Card gx false := ⟨Group221.side17140,Group221.side17140_sound⟩
def t17141 : Card gy true := ⟨Group221.side17141,Group221.side17141_sound⟩
def t17142 : Card gy true := ⟨Group221.side17142,Group221.side17142_sound⟩
def t17143 : Card gy true := ⟨Group221.side17143,Group221.side17143_sound⟩
def t17144 : Card gy true := ⟨Group221.side17144,Group221.side17144_sound⟩
def t17145 : Card gy true := ⟨Group221.side17145,Group221.side17145_sound⟩
def t17146 : Card gy true := ⟨Group221.side17146,Group221.side17146_sound⟩
def t17147 : Card gy true := ⟨Group221.side17147,Group221.side17147_sound⟩
def t17148 : Card gx false := ⟨Group221.side17148,Group221.side17148_sound⟩
def t17149 : Card gy true := ⟨Group221.side17149,Group221.side17149_sound⟩
def t17150 : Card gx false := ⟨Group221.side17150,Group221.side17150_sound⟩
def t17151 : Card gy true := ⟨Group221.side17151,Group221.side17151_sound⟩
def t17152 : Card gy true := ⟨Group221.side17152,Group221.side17152_sound⟩
def t17153 : Card gx false := ⟨Group221.side17153,Group221.side17153_sound⟩
def t17154 : Card gx false := ⟨Group221.side17154,Group221.side17154_sound⟩
def t17155 : Card gy true := ⟨Group221.side17155,Group221.side17155_sound⟩
def t17156 : Card gy true := ⟨Group221.side17156,Group221.side17156_sound⟩
def t17157 : Card gx false := ⟨Group221.side17157,Group221.side17157_sound⟩
def t17158 : Card gx false := ⟨Group221.side17158,Group221.side17158_sound⟩
def t17159 : Card gy true := ⟨Group221.side17159,Group221.side17159_sound⟩
def t17160 : Card gy true := ⟨Group221.side17160,Group221.side17160_sound⟩
def t17161 : Card gx false := ⟨Group221.side17161,Group221.side17161_sound⟩
def t17162 : Card gy true := ⟨Group221.side17162,Group221.side17162_sound⟩
def t17163 : Card gx false := ⟨Group221.side17163,Group221.side17163_sound⟩
def t17164 : Card gx false := ⟨Group221.side17164,Group221.side17164_sound⟩
def t17165 : Card gx false := ⟨Group221.side17165,Group221.side17165_sound⟩
def t17166 : Card gy true := ⟨Group221.side17166,Group221.side17166_sound⟩
def t17167 : Card gy true := ⟨Group221.side17167,Group221.side17167_sound⟩
def t17168 : Card gy true := ⟨Group221.side17168,Group221.side17168_sound⟩
def t17169 : Card gy true := ⟨Group221.side17169,Group221.side17169_sound⟩
def t17170 : Card gy true := ⟨Group221.side17170,Group221.side17170_sound⟩
def t17171 : Card gx false := ⟨Group221.side17171,Group221.side17171_sound⟩
def t17172 : Card gx false := ⟨Group221.side17172,Group221.side17172_sound⟩
def t17173 : Card gy true := ⟨Group221.side17173,Group221.side17173_sound⟩
def t17174 : Card gy true := ⟨Group221.side17174,Group221.side17174_sound⟩
def t17175 : Card gy true := ⟨Group221.side17175,Group221.side17175_sound⟩
def t17176 : Card gy true := ⟨Group221.side17176,Group221.side17176_sound⟩
def t17177 : Card gx false := ⟨Group221.side17177,Group221.side17177_sound⟩
def t17178 : Card gx false := ⟨Group221.side17178,Group221.side17178_sound⟩
def t17179 : Card gy true := ⟨Group221.side17179,Group221.side17179_sound⟩
def t17180 : Card gy true := ⟨Group222.side17180,Group222.side17180_sound⟩
def t17181 : Card gx false := ⟨Group222.side17181,Group222.side17181_sound⟩
def t17182 : Card gx false := ⟨Group222.side17182,Group222.side17182_sound⟩
def t17183 : Card gy true := ⟨Group222.side17183,Group222.side17183_sound⟩
def t17184 : Card gy true := ⟨Group222.side17184,Group222.side17184_sound⟩
def t17185 : Card gx false := ⟨Group222.side17185,Group222.side17185_sound⟩
def t17186 : Card gx false := ⟨Group222.side17186,Group222.side17186_sound⟩
def t17187 : Card gx false := ⟨Group222.side17187,Group222.side17187_sound⟩
def t17188 : Card gx false := ⟨Group222.side17188,Group222.side17188_sound⟩
def t17189 : Card gx false := ⟨Group222.side17189,Group222.side17189_sound⟩
def t17190 : Card gy true := ⟨Group222.side17190,Group222.side17190_sound⟩
def t17191 : Card gx false := ⟨Group222.side17191,Group222.side17191_sound⟩
def t17192 : Card gy true := ⟨Group222.side17192,Group222.side17192_sound⟩
def t17193 : Card gx false := ⟨Group222.side17193,Group222.side17193_sound⟩
def t17194 : Card gy true := ⟨Group222.side17194,Group222.side17194_sound⟩
def t17195 : Card gy true := ⟨Group222.side17195,Group222.side17195_sound⟩
def t17196 : Card gx false := ⟨Group222.side17196,Group222.side17196_sound⟩
def t17197 : Card gx false := ⟨Group222.side17197,Group222.side17197_sound⟩
def t17198 : Card gx false := ⟨Group222.side17198,Group222.side17198_sound⟩
def t17199 : Card gx false := ⟨Group222.side17199,Group222.side17199_sound⟩
def t17200 : Card gx false := ⟨Group222.side17200,Group222.side17200_sound⟩
def t17201 : Card gx false := ⟨Group222.side17201,Group222.side17201_sound⟩
def t17202 : Card gy true := ⟨Group222.side17202,Group222.side17202_sound⟩
def t17203 : Card gy true := ⟨Group222.side17203,Group222.side17203_sound⟩
def t17204 : Card gx false := ⟨Group222.side17204,Group222.side17204_sound⟩
def t17205 : Card gy true := ⟨Group222.side17205,Group222.side17205_sound⟩
def t17206 : Card gy true := ⟨Group222.side17206,Group222.side17206_sound⟩
def t17207 : Card gx false := ⟨Group222.side17207,Group222.side17207_sound⟩
def t17208 : Card gx false := ⟨Group222.side17208,Group222.side17208_sound⟩
def t17209 : Card gx false := ⟨Group222.side17209,Group222.side17209_sound⟩
def t17210 : Card gx false := ⟨Group222.side17210,Group222.side17210_sound⟩
def t17211 : Card gx false := ⟨Group222.side17211,Group222.side17211_sound⟩
def t17212 : Card gx false := ⟨Group222.side17212,Group222.side17212_sound⟩
def t17213 : Card gx false := ⟨Group222.side17213,Group222.side17213_sound⟩
def t17214 : Card gx false := ⟨Group222.side17214,Group222.side17214_sound⟩
def t17215 : Card gx false := ⟨Group222.side17215,Group222.side17215_sound⟩
def t17216 : Card gx false := ⟨Group222.side17216,Group222.side17216_sound⟩
def t17217 : Card gx false := ⟨Group222.side17217,Group222.side17217_sound⟩
def t17218 : Card gx false := ⟨Group222.side17218,Group222.side17218_sound⟩
def t17219 : Card gx false := ⟨Group222.side17219,Group222.side17219_sound⟩
def t17220 : Card gx false := ⟨Group222.side17220,Group222.side17220_sound⟩
def t17221 : Card gx false := ⟨Group222.side17221,Group222.side17221_sound⟩
def t17222 : Card gx false := ⟨Group222.side17222,Group222.side17222_sound⟩
def t17223 : Card gx false := ⟨Group222.side17223,Group222.side17223_sound⟩
def t17224 : Card gx false := ⟨Group222.side17224,Group222.side17224_sound⟩
def t17225 : Card gy true := ⟨Group222.side17225,Group222.side17225_sound⟩
def t17226 : Card gy true := ⟨Group222.side17226,Group222.side17226_sound⟩
def t17227 : Card gx false := ⟨Group222.side17227,Group222.side17227_sound⟩
def t17228 : Card gx false := ⟨Group222.side17228,Group222.side17228_sound⟩
def t17229 : Card gx false := ⟨Group222.side17229,Group222.side17229_sound⟩
def t17230 : Card gx false := ⟨Group222.side17230,Group222.side17230_sound⟩
def t17231 : Card gx false := ⟨Group222.side17231,Group222.side17231_sound⟩
def t17232 : Card gx false := ⟨Group222.side17232,Group222.side17232_sound⟩
def t17233 : Card gx false := ⟨Group222.side17233,Group222.side17233_sound⟩
def t17234 : Card gx false := ⟨Group222.side17234,Group222.side17234_sound⟩
def t17235 : Card gx false := ⟨Group222.side17235,Group222.side17235_sound⟩
def t17236 : Card gx false := ⟨Group222.side17236,Group222.side17236_sound⟩
def t17237 : Card gx false := ⟨Group222.side17237,Group222.side17237_sound⟩
def t17238 : Card gx false := ⟨Group222.side17238,Group222.side17238_sound⟩
def t17239 : Card gx false := ⟨Group222.side17239,Group222.side17239_sound⟩
def t17240 : Card gx false := ⟨Group222.side17240,Group222.side17240_sound⟩
def t17241 : Card gy true := ⟨Group222.side17241,Group222.side17241_sound⟩
def t17242 : Card gx false := ⟨Group222.side17242,Group222.side17242_sound⟩
def t17243 : Card gx false := ⟨Group222.side17243,Group222.side17243_sound⟩
def t17244 : Card gx false := ⟨Group222.side17244,Group222.side17244_sound⟩
def t17245 : Card gx false := ⟨Group222.side17245,Group222.side17245_sound⟩
def t17246 : Card gx false := ⟨Group222.side17246,Group222.side17246_sound⟩
def t17247 : Card gx false := ⟨Group222.side17247,Group222.side17247_sound⟩
def t17248 : Card gx false := ⟨Group222.side17248,Group222.side17248_sound⟩
def t17249 : Card gx false := ⟨Group222.side17249,Group222.side17249_sound⟩
def t17250 : Card gx false := ⟨Group222.side17250,Group222.side17250_sound⟩
def t17251 : Card gx false := ⟨Group222.side17251,Group222.side17251_sound⟩
def t17252 : Card gx false := ⟨Group222.side17252,Group222.side17252_sound⟩
def t17253 : Card gy true := ⟨Group222.side17253,Group222.side17253_sound⟩
def t17254 : Card gx false := ⟨Group222.side17254,Group222.side17254_sound⟩
def t17255 : Card gx false := ⟨Group222.side17255,Group222.side17255_sound⟩
def t17256 : Card gx false := ⟨Group222.side17256,Group222.side17256_sound⟩
def t17257 : Card gx false := ⟨Group222.side17257,Group222.side17257_sound⟩
def t17258 : Card gx false := ⟨Group222.side17258,Group222.side17258_sound⟩
def t17259 : Card gx false := ⟨Group223.side17259,Group223.side17259_sound⟩
def t17260 : Card gx false := ⟨Group223.side17260,Group223.side17260_sound⟩
def t17261 : Card gx false := ⟨Group223.side17261,Group223.side17261_sound⟩
def t17262 : Card gx false := ⟨Group223.side17262,Group223.side17262_sound⟩
def t17263 : Card gx false := ⟨Group223.side17263,Group223.side17263_sound⟩
def t17264 : Card gx false := ⟨Group223.side17264,Group223.side17264_sound⟩
def t17265 : Card gx false := ⟨Group223.side17265,Group223.side17265_sound⟩
def t17266 : Card gx false := ⟨Group223.side17266,Group223.side17266_sound⟩
def t17267 : Card gx false := ⟨Group223.side17267,Group223.side17267_sound⟩
def t17268 : Card gy true := ⟨Group223.side17268,Group223.side17268_sound⟩
def t17269 : Card gy true := ⟨Group223.side17269,Group223.side17269_sound⟩
def t17270 : Card gx false := ⟨Group223.side17270,Group223.side17270_sound⟩
def t17271 : Card gx false := ⟨Group223.side17271,Group223.side17271_sound⟩
def t17272 : Card gx false := ⟨Group223.side17272,Group223.side17272_sound⟩
def t17273 : Card gx false := ⟨Group223.side17273,Group223.side17273_sound⟩
def t17274 : Card gx false := ⟨Group223.side17274,Group223.side17274_sound⟩
def t17275 : Card gx false := ⟨Group223.side17275,Group223.side17275_sound⟩
def t17276 : Card gy true := ⟨Group223.side17276,Group223.side17276_sound⟩
def t17277 : Card gy true := ⟨Group223.side17277,Group223.side17277_sound⟩
def t17278 : Card gx false := ⟨Group223.side17278,Group223.side17278_sound⟩
def t17279 : Card gx false := ⟨Group223.side17279,Group223.side17279_sound⟩
def t17280 : Card gx false := ⟨Group223.side17280,Group223.side17280_sound⟩
def t17281 : Card gx false := ⟨Group223.side17281,Group223.side17281_sound⟩
def t17282 : Card gx false := ⟨Group223.side17282,Group223.side17282_sound⟩
def t17283 : Card gx false := ⟨Group223.side17283,Group223.side17283_sound⟩
def t17284 : Card gx false := ⟨Group223.side17284,Group223.side17284_sound⟩
def t17285 : Card gx false := ⟨Group223.side17285,Group223.side17285_sound⟩
def t17286 : Card gx false := ⟨Group223.side17286,Group223.side17286_sound⟩
def t17287 : Card gx false := ⟨Group223.side17287,Group223.side17287_sound⟩
def t17288 : Card gx false := ⟨Group223.side17288,Group223.side17288_sound⟩
def t17289 : Card gx false := ⟨Group223.side17289,Group223.side17289_sound⟩
def t17290 : Card gx false := ⟨Group223.side17290,Group223.side17290_sound⟩
def t17291 : Card gx false := ⟨Group223.side17291,Group223.side17291_sound⟩
def t17292 : Card gx false := ⟨Group223.side17292,Group223.side17292_sound⟩
def t17293 : Card gx false := ⟨Group223.side17293,Group223.side17293_sound⟩
def t17294 : Card gx false := ⟨Group223.side17294,Group223.side17294_sound⟩
def t17295 : Card gx false := ⟨Group223.side17295,Group223.side17295_sound⟩
def t17296 : Card gx false := ⟨Group223.side17296,Group223.side17296_sound⟩
def t17297 : Card gx false := ⟨Group223.side17297,Group223.side17297_sound⟩
def t17298 : Card gx false := ⟨Group223.side17298,Group223.side17298_sound⟩
def t17299 : Card gx false := ⟨Group223.side17299,Group223.side17299_sound⟩
def t17300 : Card gx false := ⟨Group223.side17300,Group223.side17300_sound⟩
def t17301 : Card gx false := ⟨Group223.side17301,Group223.side17301_sound⟩
def t17302 : Card gy true := ⟨Group223.side17302,Group223.side17302_sound⟩
def t17303 : Card gy true := ⟨Group223.side17303,Group223.side17303_sound⟩
def t17304 : Card gx false := ⟨Group223.side17304,Group223.side17304_sound⟩
def t17305 : Card gx false := ⟨Group223.side17305,Group223.side17305_sound⟩
def t17306 : Card gx false := ⟨Group223.side17306,Group223.side17306_sound⟩
def t17307 : Card gx false := ⟨Group223.side17307,Group223.side17307_sound⟩
def t17308 : Card gx false := ⟨Group223.side17308,Group223.side17308_sound⟩
def t17309 : Card gx false := ⟨Group223.side17309,Group223.side17309_sound⟩
def t17310 : Card gx false := ⟨Group223.side17310,Group223.side17310_sound⟩
def t17311 : Card gx false := ⟨Group223.side17311,Group223.side17311_sound⟩
def t17312 : Card gx false := ⟨Group223.side17312,Group223.side17312_sound⟩
def t17313 : Card gx false := ⟨Group223.side17313,Group223.side17313_sound⟩
def t17314 : Card gx false := ⟨Group223.side17314,Group223.side17314_sound⟩
def t17315 : Card gy true := ⟨Group223.side17315,Group223.side17315_sound⟩
def t17316 : Card gx false := ⟨Group223.side17316,Group223.side17316_sound⟩
def t17317 : Card gx false := ⟨Group223.side17317,Group223.side17317_sound⟩
def t17318 : Card gx false := ⟨Group223.side17318,Group223.side17318_sound⟩
def t17319 : Card gx false := ⟨Group223.side17319,Group223.side17319_sound⟩
def t17320 : Card gx false := ⟨Group223.side17320,Group223.side17320_sound⟩
def t17321 : Card gx false := ⟨Group223.side17321,Group223.side17321_sound⟩
def t17322 : Card gx false := ⟨Group223.side17322,Group223.side17322_sound⟩
def t17323 : Card gx false := ⟨Group223.side17323,Group223.side17323_sound⟩
def t17324 : Card gx false := ⟨Group223.side17324,Group223.side17324_sound⟩
def t17325 : Card gx false := ⟨Group223.side17325,Group223.side17325_sound⟩
def t17326 : Card gx false := ⟨Group223.side17326,Group223.side17326_sound⟩
def t17327 : Card gy true := ⟨Group223.side17327,Group223.side17327_sound⟩
def t17328 : Card gx false := ⟨Group223.side17328,Group223.side17328_sound⟩
def t17329 : Card gy true := ⟨Group223.side17329,Group223.side17329_sound⟩
def t17330 : Card gx false := ⟨Group223.side17330,Group223.side17330_sound⟩
def t17331 : Card gx false := ⟨Group223.side17331,Group223.side17331_sound⟩
def t17332 : Card gx false := ⟨Group223.side17332,Group223.side17332_sound⟩
def t17333 : Card gx false := ⟨Group223.side17333,Group223.side17333_sound⟩
def t17334 : Card gx false := ⟨Group223.side17334,Group223.side17334_sound⟩
def t17335 : Card gx false := ⟨Group223.side17335,Group223.side17335_sound⟩
def t17336 : Card gy true := ⟨Group223.side17336,Group223.side17336_sound⟩
def t17337 : Card gy true := ⟨Group223.side17337,Group223.side17337_sound⟩
def t17338 : Card gx false := ⟨Group223.side17338,Group223.side17338_sound⟩
def t17339 : Card gx false := ⟨Group223.side17339,Group223.side17339_sound⟩
def t17340 : Card gx false := ⟨Group223.side17340,Group223.side17340_sound⟩
def t17341 : Card gx false := ⟨Group223.side17341,Group223.side17341_sound⟩
def t17342 : Card gx false := ⟨Group223.side17342,Group223.side17342_sound⟩
def t17343 : Card gx false := ⟨Group223.side17343,Group223.side17343_sound⟩
def t17344 : Card gx false := ⟨Group223.side17344,Group223.side17344_sound⟩
def t17345 : Card gx false := ⟨Group223.side17345,Group223.side17345_sound⟩
def t17346 : Card gy true := ⟨Group223.side17346,Group223.side17346_sound⟩
def t17347 : Card gy true := ⟨Group223.side17347,Group223.side17347_sound⟩
def t17348 : Card gx false := ⟨Group224.side17348,Group224.side17348_sound⟩
def t17349 : Card gx false := ⟨Group224.side17349,Group224.side17349_sound⟩
def t17350 : Card gx false := ⟨Group224.side17350,Group224.side17350_sound⟩
def t17351 : Card gx false := ⟨Group224.side17351,Group224.side17351_sound⟩
def t17352 : Card gx false := ⟨Group224.side17352,Group224.side17352_sound⟩
def t17353 : Card gx false := ⟨Group224.side17353,Group224.side17353_sound⟩
def t17354 : Card gx false := ⟨Group224.side17354,Group224.side17354_sound⟩
def t17355 : Card gx false := ⟨Group224.side17355,Group224.side17355_sound⟩
def t17356 : Card gx false := ⟨Group224.side17356,Group224.side17356_sound⟩
def t17357 : Card gx false := ⟨Group224.side17357,Group224.side17357_sound⟩
def t17358 : Card gx false := ⟨Group224.side17358,Group224.side17358_sound⟩
def t17359 : Card gx false := ⟨Group224.side17359,Group224.side17359_sound⟩
def t17360 : Card gx false := ⟨Group224.side17360,Group224.side17360_sound⟩
def t17361 : Card gx false := ⟨Group224.side17361,Group224.side17361_sound⟩
def t17362 : Card gx false := ⟨Group224.side17362,Group224.side17362_sound⟩
def t17363 : Card gy true := ⟨Group224.side17363,Group224.side17363_sound⟩
def t17364 : Card gy true := ⟨Group224.side17364,Group224.side17364_sound⟩
def t17365 : Card gx false := ⟨Group224.side17365,Group224.side17365_sound⟩
def t17366 : Card gx false := ⟨Group224.side17366,Group224.side17366_sound⟩
def t17367 : Card gx false := ⟨Group224.side17367,Group224.side17367_sound⟩
def t17368 : Card gy true := ⟨Group224.side17368,Group224.side17368_sound⟩
def t17369 : Card gy true := ⟨Group224.side17369,Group224.side17369_sound⟩
def t17370 : Card gx false := ⟨Group224.side17370,Group224.side17370_sound⟩
def t17371 : Card gx false := ⟨Group224.side17371,Group224.side17371_sound⟩
def t17372 : Card gx false := ⟨Group224.side17372,Group224.side17372_sound⟩
def t17373 : Card gy true := ⟨Group224.side17373,Group224.side17373_sound⟩
def t17374 : Card gy true := ⟨Group224.side17374,Group224.side17374_sound⟩
def t17375 : Card gy true := ⟨Group224.side17375,Group224.side17375_sound⟩
def t17376 : Card gy true := ⟨Group224.side17376,Group224.side17376_sound⟩
def t17377 : Card gx false := ⟨Group224.side17377,Group224.side17377_sound⟩
def t17378 : Card gx false := ⟨Group224.side17378,Group224.side17378_sound⟩
def t17379 : Card gy true := ⟨Group224.side17379,Group224.side17379_sound⟩
def t17380 : Card gx false := ⟨Group224.side17380,Group224.side17380_sound⟩
def t17381 : Card gy true := ⟨Group224.side17381,Group224.side17381_sound⟩
def t17382 : Card gx false := ⟨Group224.side17382,Group224.side17382_sound⟩
def t17383 : Card gy true := ⟨Group224.side17383,Group224.side17383_sound⟩
def t17384 : Card gy true := ⟨Group224.side17384,Group224.side17384_sound⟩
def t17385 : Card gx false := ⟨Group224.side17385,Group224.side17385_sound⟩
def t17386 : Card gx false := ⟨Group224.side17386,Group224.side17386_sound⟩
def t17387 : Card gx false := ⟨Group224.side17387,Group224.side17387_sound⟩
def t17388 : Card gx false := ⟨Group224.side17388,Group224.side17388_sound⟩
def t17389 : Card gx false := ⟨Group224.side17389,Group224.side17389_sound⟩
def t17390 : Card gx false := ⟨Group224.side17390,Group224.side17390_sound⟩
def t17391 : Card gx false := ⟨Group224.side17391,Group224.side17391_sound⟩
def t17392 : Card gx false := ⟨Group224.side17392,Group224.side17392_sound⟩
def t17393 : Card gx false := ⟨Group224.side17393,Group224.side17393_sound⟩
def t17394 : Card gx false := ⟨Group224.side17394,Group224.side17394_sound⟩
def t17395 : Card gy true := ⟨Group224.side17395,Group224.side17395_sound⟩
def t17396 : Card gy true := ⟨Group224.side17396,Group224.side17396_sound⟩
def t17397 : Card gx false := ⟨Group224.side17397,Group224.side17397_sound⟩
def t17398 : Card gx false := ⟨Group224.side17398,Group224.side17398_sound⟩
def t17399 : Card gx false := ⟨Group224.side17399,Group224.side17399_sound⟩
def t17400 : Card gx false := ⟨Group224.side17400,Group224.side17400_sound⟩
def t17401 : Card gy true := ⟨Group224.side17401,Group224.side17401_sound⟩
def t17402 : Card gy true := ⟨Group224.side17402,Group224.side17402_sound⟩
def t17403 : Card gy true := ⟨Group225.side17403,Group225.side17403_sound⟩
def t17404 : Card gy true := ⟨Group225.side17404,Group225.side17404_sound⟩
def t17405 : Card gx false := ⟨Group225.side17405,Group225.side17405_sound⟩
def t17406 : Card gx false := ⟨Group225.side17406,Group225.side17406_sound⟩
def t17407 : Card gy true := ⟨Group225.side17407,Group225.side17407_sound⟩
def t17408 : Card gy true := ⟨Group225.side17408,Group225.side17408_sound⟩
def t17409 : Card gx false := ⟨Group225.side17409,Group225.side17409_sound⟩
def t17410 : Card gx false := ⟨Group225.side17410,Group225.side17410_sound⟩
def t17411 : Card gx false := ⟨Group225.side17411,Group225.side17411_sound⟩
def t17412 : Card gx false := ⟨Group225.side17412,Group225.side17412_sound⟩
def t17413 : Card gx false := ⟨Group225.side17413,Group225.side17413_sound⟩
def t17414 : Card gx false := ⟨Group225.side17414,Group225.side17414_sound⟩
def t17415 : Card gx false := ⟨Group225.side17415,Group225.side17415_sound⟩
def t17416 : Card gx false := ⟨Group225.side17416,Group225.side17416_sound⟩
def t17417 : Card gx false := ⟨Group225.side17417,Group225.side17417_sound⟩
def t17418 : Card gx false := ⟨Group225.side17418,Group225.side17418_sound⟩
def t17419 : Card gy true := ⟨Group225.side17419,Group225.side17419_sound⟩
def t17420 : Card gy true := ⟨Group225.side17420,Group225.side17420_sound⟩
def t17421 : Card gy true := ⟨Group225.side17421,Group225.side17421_sound⟩
def t17422 : Card gy true := ⟨Group225.side17422,Group225.side17422_sound⟩
def t17423 : Card gy true := ⟨Group225.side17423,Group225.side17423_sound⟩
def t17424 : Card gy true := ⟨Group225.side17424,Group225.side17424_sound⟩
def t17425 : Card gx false := ⟨Group225.side17425,Group225.side17425_sound⟩
def t17426 : Card gx false := ⟨Group225.side17426,Group225.side17426_sound⟩
def t17427 : Card gx false := ⟨Group225.side17427,Group225.side17427_sound⟩
def t17428 : Card gx false := ⟨Group225.side17428,Group225.side17428_sound⟩
def t17429 : Card gx false := ⟨Group225.side17429,Group225.side17429_sound⟩
def t17430 : Card gx false := ⟨Group225.side17430,Group225.side17430_sound⟩
def t17431 : Card gx false := ⟨Group225.side17431,Group225.side17431_sound⟩
def t17432 : Card gx false := ⟨Group225.side17432,Group225.side17432_sound⟩
def t17433 : Card gx false := ⟨Group225.side17433,Group225.side17433_sound⟩
def t17434 : Card gx false := ⟨Group225.side17434,Group225.side17434_sound⟩
def t17435 : Card gx false := ⟨Group225.side17435,Group225.side17435_sound⟩
def t17436 : Card gx false := ⟨Group225.side17436,Group225.side17436_sound⟩
def t17437 : Card gx false := ⟨Group225.side17437,Group225.side17437_sound⟩
def t17438 : Card gx false := ⟨Group225.side17438,Group225.side17438_sound⟩
def t17439 : Card gx false := ⟨Group225.side17439,Group225.side17439_sound⟩
def t17440 : Card gx false := ⟨Group225.side17440,Group225.side17440_sound⟩
def t17441 : Card gx false := ⟨Group225.side17441,Group225.side17441_sound⟩
def t17442 : Card gx false := ⟨Group225.side17442,Group225.side17442_sound⟩
def t17443 : Card gx false := ⟨Group225.side17443,Group225.side17443_sound⟩
def t17444 : Card gx false := ⟨Group225.side17444,Group225.side17444_sound⟩
def t17445 : Card gx false := ⟨Group225.side17445,Group225.side17445_sound⟩
def t17446 : Card gx false := ⟨Group225.side17446,Group225.side17446_sound⟩
def t17447 : Card gx false := ⟨Group225.side17447,Group225.side17447_sound⟩
def t17448 : Card gx false := ⟨Group225.side17448,Group225.side17448_sound⟩
def t17449 : Card gx false := ⟨Group225.side17449,Group225.side17449_sound⟩
def t17450 : Card gx false := ⟨Group225.side17450,Group225.side17450_sound⟩
def t17451 : Card gx false := ⟨Group225.side17451,Group225.side17451_sound⟩
def t17452 : Card gx false := ⟨Group225.side17452,Group225.side17452_sound⟩
def t17453 : Card gx false := ⟨Group225.side17453,Group225.side17453_sound⟩
def t17454 : Card gx false := ⟨Group225.side17454,Group225.side17454_sound⟩
def t17455 : Card gx false := ⟨Group225.side17455,Group225.side17455_sound⟩
def t17456 : Card gx false := ⟨Group225.side17456,Group225.side17456_sound⟩
def t17457 : Card gx false := ⟨Group225.side17457,Group225.side17457_sound⟩
def t17458 : Card gx false := ⟨Group225.side17458,Group225.side17458_sound⟩
def t17459 : Card gx false := ⟨Group225.side17459,Group225.side17459_sound⟩
def t17460 : Card gx false := ⟨Group225.side17460,Group225.side17460_sound⟩
def t17461 : Card gx false := ⟨Group225.side17461,Group225.side17461_sound⟩
def t17462 : Card gx false := ⟨Group225.side17462,Group225.side17462_sound⟩
def t17463 : Card gx false := ⟨Group225.side17463,Group225.side17463_sound⟩
def t17464 : Card gx false := ⟨Group225.side17464,Group225.side17464_sound⟩
def t17465 : Card gx false := ⟨Group225.side17465,Group225.side17465_sound⟩
def t17466 : Card gx false := ⟨Group225.side17466,Group225.side17466_sound⟩
def t17467 : Card gx false := ⟨Group225.side17467,Group225.side17467_sound⟩
def t17468 : Card gx false := ⟨Group225.side17468,Group225.side17468_sound⟩
def t17469 : Card gx false := ⟨Group225.side17469,Group225.side17469_sound⟩
def t17470 : Card gx false := ⟨Group225.side17470,Group225.side17470_sound⟩
def t17471 : Card gx false := ⟨Group225.side17471,Group225.side17471_sound⟩
def t17472 : Card gx false := ⟨Group226.side17472,Group226.side17472_sound⟩
def t17473 : Card gx false := ⟨Group226.side17473,Group226.side17473_sound⟩
def t17474 : Card gx false := ⟨Group226.side17474,Group226.side17474_sound⟩
def t17475 : Card gx false := ⟨Group226.side17475,Group226.side17475_sound⟩
def t17476 : Card gx false := ⟨Group226.side17476,Group226.side17476_sound⟩
def t17477 : Card gx false := ⟨Group226.side17477,Group226.side17477_sound⟩
def t17478 : Card gy true := ⟨Group226.side17478,Group226.side17478_sound⟩
def t17479 : Card gy true := ⟨Group226.side17479,Group226.side17479_sound⟩
def t17480 : Card gx false := ⟨Group226.side17480,Group226.side17480_sound⟩
def t17481 : Card gy true := ⟨Group226.side17481,Group226.side17481_sound⟩
def t17482 : Card gy true := ⟨Group226.side17482,Group226.side17482_sound⟩
def t17483 : Card gy true := ⟨Group226.side17483,Group226.side17483_sound⟩
def t17484 : Card gx false := ⟨Group226.side17484,Group226.side17484_sound⟩
def t17485 : Card gy true := ⟨Group226.side17485,Group226.side17485_sound⟩
def t17486 : Card gx false := ⟨Group226.side17486,Group226.side17486_sound⟩
def t17487 : Card gx false := ⟨Group226.side17487,Group226.side17487_sound⟩
def t17488 : Card gx false := ⟨Group226.side17488,Group226.side17488_sound⟩
def t17489 : Card gx false := ⟨Group226.side17489,Group226.side17489_sound⟩
def t17490 : Card gx false := ⟨Group226.side17490,Group226.side17490_sound⟩
def t17491 : Card gx false := ⟨Group226.side17491,Group226.side17491_sound⟩
def t17492 : Card gx false := ⟨Group226.side17492,Group226.side17492_sound⟩
def t17493 : Card gx false := ⟨Group226.side17493,Group226.side17493_sound⟩
def t17494 : Card gx false := ⟨Group226.side17494,Group226.side17494_sound⟩
def t17495 : Card gx false := ⟨Group226.side17495,Group226.side17495_sound⟩
def t17496 : Card gx false := ⟨Group226.side17496,Group226.side17496_sound⟩
def t17497 : Card gx false := ⟨Group226.side17497,Group226.side17497_sound⟩
def t17498 : Card gx false := ⟨Group226.side17498,Group226.side17498_sound⟩
def t17499 : Card gx false := ⟨Group226.side17499,Group226.side17499_sound⟩
def t17500 : Card gx false := ⟨Group226.side17500,Group226.side17500_sound⟩
def t17501 : Card gx false := ⟨Group226.side17501,Group226.side17501_sound⟩
def t17502 : Card gx false := ⟨Group226.side17502,Group226.side17502_sound⟩
def t17503 : Card gx false := ⟨Group226.side17503,Group226.side17503_sound⟩
def t17504 : Card gx false := ⟨Group226.side17504,Group226.side17504_sound⟩
def t17505 : Card gx false := ⟨Group226.side17505,Group226.side17505_sound⟩
def t17506 : Card gy true := ⟨Group226.side17506,Group226.side17506_sound⟩
def t17507 : Card gy true := ⟨Group226.side17507,Group226.side17507_sound⟩
def t17508 : Card gx false := ⟨Group226.side17508,Group226.side17508_sound⟩
def t17509 : Card gx false := ⟨Group226.side17509,Group226.side17509_sound⟩
def t17510 : Card gy true := ⟨Group226.side17510,Group226.side17510_sound⟩
def t17511 : Card gy true := ⟨Group226.side17511,Group226.side17511_sound⟩
def t17512 : Card gx false := ⟨Group226.side17512,Group226.side17512_sound⟩
def t17513 : Card gx false := ⟨Group226.side17513,Group226.side17513_sound⟩
def t17514 : Card gx false := ⟨Group226.side17514,Group226.side17514_sound⟩
def t17515 : Card gx false := ⟨Group226.side17515,Group226.side17515_sound⟩
def t17516 : Card gx false := ⟨Group226.side17516,Group226.side17516_sound⟩
def t17517 : Card gx false := ⟨Group226.side17517,Group226.side17517_sound⟩
def t17518 : Card gx false := ⟨Group226.side17518,Group226.side17518_sound⟩
def t17519 : Card gx false := ⟨Group226.side17519,Group226.side17519_sound⟩
def t17520 : Card gx false := ⟨Group226.side17520,Group226.side17520_sound⟩
def t17521 : Card gx false := ⟨Group226.side17521,Group226.side17521_sound⟩
def t17522 : Card gx false := ⟨Group226.side17522,Group226.side17522_sound⟩
def t17523 : Card gx false := ⟨Group226.side17523,Group226.side17523_sound⟩
def t17524 : Card gx false := ⟨Group226.side17524,Group226.side17524_sound⟩
def t17525 : Card gx false := ⟨Group226.side17525,Group226.side17525_sound⟩
def t17526 : Card gx false := ⟨Group226.side17526,Group226.side17526_sound⟩
def t17527 : Card gx false := ⟨Group227.side17527,Group227.side17527_sound⟩
def t17528 : Card gx false := ⟨Group227.side17528,Group227.side17528_sound⟩
def t17529 : Card gx false := ⟨Group227.side17529,Group227.side17529_sound⟩
def t17530 : Card gx false := ⟨Group227.side17530,Group227.side17530_sound⟩
def t17531 : Card gx false := ⟨Group227.side17531,Group227.side17531_sound⟩
def t17532 : Card gx false := ⟨Group227.side17532,Group227.side17532_sound⟩
def t17533 : Card gx false := ⟨Group227.side17533,Group227.side17533_sound⟩
def t17534 : Card gx false := ⟨Group227.side17534,Group227.side17534_sound⟩
def t17535 : Card gx false := ⟨Group227.side17535,Group227.side17535_sound⟩
def t17536 : Card gx false := ⟨Group227.side17536,Group227.side17536_sound⟩
def t17537 : Card gx false := ⟨Group227.side17537,Group227.side17537_sound⟩
def t17538 : Card gx false := ⟨Group227.side17538,Group227.side17538_sound⟩
def t17539 : Card gx false := ⟨Group227.side17539,Group227.side17539_sound⟩
def t17540 : Card gx false := ⟨Group227.side17540,Group227.side17540_sound⟩
def t17541 : Card gx false := ⟨Group227.side17541,Group227.side17541_sound⟩
def t17542 : Card gy true := ⟨Group227.side17542,Group227.side17542_sound⟩
def t17543 : Card gy true := ⟨Group227.side17543,Group227.side17543_sound⟩
def t17544 : Card gy true := ⟨Group227.side17544,Group227.side17544_sound⟩
def t17545 : Card gy true := ⟨Group227.side17545,Group227.side17545_sound⟩
def t17546 : Card gx false := ⟨Group227.side17546,Group227.side17546_sound⟩
def t17547 : Card gx false := ⟨Group227.side17547,Group227.side17547_sound⟩
def t17548 : Card gx false := ⟨Group227.side17548,Group227.side17548_sound⟩
def t17549 : Card gx false := ⟨Group227.side17549,Group227.side17549_sound⟩
def t17550 : Card gx false := ⟨Group227.side17550,Group227.side17550_sound⟩
def t17551 : Card gx false := ⟨Group227.side17551,Group227.side17551_sound⟩
def t17552 : Card gx false := ⟨Group227.side17552,Group227.side17552_sound⟩
def t17553 : Card gx false := ⟨Group227.side17553,Group227.side17553_sound⟩
def t17554 : Card gx false := ⟨Group227.side17554,Group227.side17554_sound⟩
def t17555 : Card gy true := ⟨Group227.side17555,Group227.side17555_sound⟩
def t17556 : Card gy true := ⟨Group227.side17556,Group227.side17556_sound⟩
def t17557 : Card gx false := ⟨Group227.side17557,Group227.side17557_sound⟩
def t17558 : Card gx false := ⟨Group227.side17558,Group227.side17558_sound⟩
def t17559 : Card gx false := ⟨Group227.side17559,Group227.side17559_sound⟩
def t17560 : Card gx false := ⟨Group227.side17560,Group227.side17560_sound⟩
def t17561 : Card gx false := ⟨Group227.side17561,Group227.side17561_sound⟩
def t17562 : Card gx false := ⟨Group227.side17562,Group227.side17562_sound⟩
def t17563 : Card gx false := ⟨Group227.side17563,Group227.side17563_sound⟩
def t17564 : Card gx false := ⟨Group227.side17564,Group227.side17564_sound⟩
def t17565 : Card gx false := ⟨Group227.side17565,Group227.side17565_sound⟩
def t17566 : Card gx false := ⟨Group227.side17566,Group227.side17566_sound⟩
def t17567 : Card gx false := ⟨Group227.side17567,Group227.side17567_sound⟩
def t17568 : Card gx false := ⟨Group227.side17568,Group227.side17568_sound⟩
def t17569 : Card gx false := ⟨Group227.side17569,Group227.side17569_sound⟩
def t17570 : Card gx false := ⟨Group227.side17570,Group227.side17570_sound⟩
def t17571 : Card gx false := ⟨Group227.side17571,Group227.side17571_sound⟩
def t17572 : Card gx false := ⟨Group227.side17572,Group227.side17572_sound⟩
def t17573 : Card gx false := ⟨Group227.side17573,Group227.side17573_sound⟩
def t17574 : Card gx false := ⟨Group227.side17574,Group227.side17574_sound⟩
def t17575 : Card gx false := ⟨Group227.side17575,Group227.side17575_sound⟩
def t17576 : Card gy true := ⟨Group227.side17576,Group227.side17576_sound⟩
def t17577 : Card gy true := ⟨Group227.side17577,Group227.side17577_sound⟩
def t17578 : Card gx false := ⟨Group227.side17578,Group227.side17578_sound⟩
def t17579 : Card gx false := ⟨Group227.side17579,Group227.side17579_sound⟩
def t17580 : Card gx false := ⟨Group227.side17580,Group227.side17580_sound⟩
def t17581 : Card gx false := ⟨Group227.side17581,Group227.side17581_sound⟩
def t17582 : Card gx false := ⟨Group227.side17582,Group227.side17582_sound⟩
def t17583 : Card gx false := ⟨Group227.side17583,Group227.side17583_sound⟩
def t17584 : Card gx false := ⟨Group227.side17584,Group227.side17584_sound⟩
def t17585 : Card gx false := ⟨Group227.side17585,Group227.side17585_sound⟩
def t17586 : Card gx false := ⟨Group227.side17586,Group227.side17586_sound⟩
def t17587 : Card gx false := ⟨Group227.side17587,Group227.side17587_sound⟩
def t17588 : Card gx false := ⟨Group227.side17588,Group227.side17588_sound⟩
def t17589 : Card gx false := ⟨Group227.side17589,Group227.side17589_sound⟩
def t17590 : Card gx false := ⟨Group227.side17590,Group227.side17590_sound⟩
def t17591 : Card gx false := ⟨Group227.side17591,Group227.side17591_sound⟩
def t17592 : Card gx false := ⟨Group227.side17592,Group227.side17592_sound⟩
def t17593 : Card gx false := ⟨Group227.side17593,Group227.side17593_sound⟩
def t17594 : Card gx false := ⟨Group227.side17594,Group227.side17594_sound⟩
def t17595 : Card gx false := ⟨Group227.side17595,Group227.side17595_sound⟩
def t17596 : Card gx false := ⟨Group227.side17596,Group227.side17596_sound⟩
def t17597 : Card gx false := ⟨Group227.side17597,Group227.side17597_sound⟩
def t17598 : Card gx false := ⟨Group227.side17598,Group227.side17598_sound⟩
def t17599 : Card gy true := ⟨Group227.side17599,Group227.side17599_sound⟩
def t17600 : Card gy true := ⟨Group227.side17600,Group227.side17600_sound⟩
def t17601 : Card gy true := ⟨Group227.side17601,Group227.side17601_sound⟩
def t17602 : Card gy true := ⟨Group227.side17602,Group227.side17602_sound⟩
def t17603 : Card gy true := ⟨Group227.side17603,Group227.side17603_sound⟩
def t17604 : Card gy true := ⟨Group227.side17604,Group227.side17604_sound⟩
def t17605 : Card gy true := ⟨Group227.side17605,Group227.side17605_sound⟩
def t17606 : Card gy true := ⟨Group227.side17606,Group227.side17606_sound⟩
def t17607 : Card gx false := ⟨Group228.side17607,Group228.side17607_sound⟩
def t17608 : Card gy true := ⟨Group228.side17608,Group228.side17608_sound⟩
def t17609 : Card gy true := ⟨Group228.side17609,Group228.side17609_sound⟩
def t17610 : Card gy true := ⟨Group228.side17610,Group228.side17610_sound⟩
def t17611 : Card gy true := ⟨Group228.side17611,Group228.side17611_sound⟩
def t17612 : Card gx false := ⟨Group228.side17612,Group228.side17612_sound⟩
def t17613 : Card gy true := ⟨Group228.side17613,Group228.side17613_sound⟩
def t17614 : Card gy true := ⟨Group228.side17614,Group228.side17614_sound⟩
def t17615 : Card gx false := ⟨Group228.side17615,Group228.side17615_sound⟩
def t17616 : Card gx false := ⟨Group228.side17616,Group228.side17616_sound⟩
def t17617 : Card gy true := ⟨Group228.side17617,Group228.side17617_sound⟩
def t17618 : Card gy true := ⟨Group228.side17618,Group228.side17618_sound⟩
def t17619 : Card gy true := ⟨Group228.side17619,Group228.side17619_sound⟩
def t17620 : Card gy true := ⟨Group228.side17620,Group228.side17620_sound⟩
def t17621 : Card gy true := ⟨Group228.side17621,Group228.side17621_sound⟩
def t17622 : Card gy true := ⟨Group228.side17622,Group228.side17622_sound⟩
def t17623 : Card gy true := ⟨Group228.side17623,Group228.side17623_sound⟩
def t17624 : Card gx false := ⟨Group228.side17624,Group228.side17624_sound⟩
def t17625 : Card gx false := ⟨Group228.side17625,Group228.side17625_sound⟩
def t17626 : Card gx false := ⟨Group228.side17626,Group228.side17626_sound⟩
def t17627 : Card gx false := ⟨Group228.side17627,Group228.side17627_sound⟩
def t17628 : Card gx false := ⟨Group228.side17628,Group228.side17628_sound⟩
def t17629 : Card gx false := ⟨Group228.side17629,Group228.side17629_sound⟩
def t17630 : Card gx false := ⟨Group228.side17630,Group228.side17630_sound⟩
def t17631 : Card gx false := ⟨Group228.side17631,Group228.side17631_sound⟩
def t17632 : Card gy true := ⟨Group228.side17632,Group228.side17632_sound⟩
def t17633 : Card gy true := ⟨Group228.side17633,Group228.side17633_sound⟩
def t17634 : Card gy true := ⟨Group228.side17634,Group228.side17634_sound⟩
def t17635 : Card gy true := ⟨Group228.side17635,Group228.side17635_sound⟩
def t17636 : Card gy true := ⟨Group228.side17636,Group228.side17636_sound⟩
def t17637 : Card gy true := ⟨Group228.side17637,Group228.side17637_sound⟩
def t17638 : Card gy true := ⟨Group228.side17638,Group228.side17638_sound⟩
def t17639 : Card gy true := ⟨Group228.side17639,Group228.side17639_sound⟩
def t17640 : Card gy true := ⟨Group228.side17640,Group228.side17640_sound⟩
def t17641 : Card gy true := ⟨Group228.side17641,Group228.side17641_sound⟩
def t17642 : Card gy true := ⟨Group228.side17642,Group228.side17642_sound⟩
def t17643 : Card gy true := ⟨Group228.side17643,Group228.side17643_sound⟩
def t17644 : Card gx false := ⟨Group228.side17644,Group228.side17644_sound⟩
def t17645 : Card gy true := ⟨Group228.side17645,Group228.side17645_sound⟩
def t17646 : Card gy true := ⟨Group228.side17646,Group228.side17646_sound⟩
def t17647 : Card gy true := ⟨Group228.side17647,Group228.side17647_sound⟩
def t17648 : Card gy true := ⟨Group228.side17648,Group228.side17648_sound⟩
def t17649 : Card gy true := ⟨Group228.side17649,Group228.side17649_sound⟩
def t17650 : Card gx false := ⟨Group228.side17650,Group228.side17650_sound⟩
def t17651 : Card gx false := ⟨Group228.side17651,Group228.side17651_sound⟩
def t17652 : Card gx false := ⟨Group228.side17652,Group228.side17652_sound⟩
def t17653 : Card gx false := ⟨Group228.side17653,Group228.side17653_sound⟩
def t17654 : Card gx false := ⟨Group228.side17654,Group228.side17654_sound⟩
def t17655 : Card gx false := ⟨Group228.side17655,Group228.side17655_sound⟩
def t17656 : Card gx false := ⟨Group228.side17656,Group228.side17656_sound⟩
def t17657 : Card gx false := ⟨Group228.side17657,Group228.side17657_sound⟩
def t17658 : Card gx false := ⟨Group228.side17658,Group228.side17658_sound⟩
def t17659 : Card gx false := ⟨Group228.side17659,Group228.side17659_sound⟩
def t17660 : Card gx false := ⟨Group228.side17660,Group228.side17660_sound⟩
def t17661 : Card gx false := ⟨Group228.side17661,Group228.side17661_sound⟩
def t17662 : Card gx false := ⟨Group228.side17662,Group228.side17662_sound⟩
def t17663 : Card gx false := ⟨Group228.side17663,Group228.side17663_sound⟩
def t17664 : Card gx false := ⟨Group228.side17664,Group228.side17664_sound⟩
def t17665 : Card gx false := ⟨Group228.side17665,Group228.side17665_sound⟩
def t17666 : Card gx false := ⟨Group228.side17666,Group228.side17666_sound⟩
def t17667 : Card gx false := ⟨Group228.side17667,Group228.side17667_sound⟩
def t17668 : Card gx false := ⟨Group228.side17668,Group228.side17668_sound⟩
def t17669 : Card gx false := ⟨Group228.side17669,Group228.side17669_sound⟩
def t17670 : Card gx false := ⟨Group228.side17670,Group228.side17670_sound⟩
def t17671 : Card gx false := ⟨Group228.side17671,Group228.side17671_sound⟩
def t17672 : Card gx false := ⟨Group228.side17672,Group228.side17672_sound⟩
def t17673 : Card gx false := ⟨Group228.side17673,Group228.side17673_sound⟩
def t17674 : Card gx false := ⟨Group228.side17674,Group228.side17674_sound⟩
def t17675 : Card gx false := ⟨Group228.side17675,Group228.side17675_sound⟩
def t17676 : Card gx false := ⟨Group228.side17676,Group228.side17676_sound⟩
def t17677 : Card gx false := ⟨Group228.side17677,Group228.side17677_sound⟩
def t17678 : Card gx false := ⟨Group228.side17678,Group228.side17678_sound⟩
def t17679 : Card gx false := ⟨Group228.side17679,Group228.side17679_sound⟩
def t17680 : Card gx false := ⟨Group228.side17680,Group228.side17680_sound⟩
def t17681 : Card gx false := ⟨Group228.side17681,Group228.side17681_sound⟩
def t17682 : Card gx false := ⟨Group228.side17682,Group228.side17682_sound⟩
def t17683 : Card gx false := ⟨Group228.side17683,Group228.side17683_sound⟩
def t17684 : Card gx false := ⟨Group228.side17684,Group228.side17684_sound⟩
def t17685 : Card gx false := ⟨Group228.side17685,Group228.side17685_sound⟩
def t17686 : Card gx false := ⟨Group228.side17686,Group228.side17686_sound⟩
def t17687 : Card gx false := ⟨Group228.side17687,Group228.side17687_sound⟩
def t17688 : Card gx false := ⟨Group228.side17688,Group228.side17688_sound⟩
def t17689 : Card gx false := ⟨Group228.side17689,Group228.side17689_sound⟩
def t17690 : Card gx false := ⟨Group228.side17690,Group228.side17690_sound⟩
def t17691 : Card gx false := ⟨Group228.side17691,Group228.side17691_sound⟩
def t17692 : Card gx false := ⟨Group229.side17692,Group229.side17692_sound⟩
def t17693 : Card gx false := ⟨Group229.side17693,Group229.side17693_sound⟩
def t17694 : Card gx false := ⟨Group229.side17694,Group229.side17694_sound⟩
def t17695 : Card gx false := ⟨Group229.side17695,Group229.side17695_sound⟩
def t17696 : Card gx false := ⟨Group229.side17696,Group229.side17696_sound⟩
def t17697 : Card gx false := ⟨Group229.side17697,Group229.side17697_sound⟩
def t17698 : Card gx false := ⟨Group229.side17698,Group229.side17698_sound⟩
def t17699 : Card gx false := ⟨Group229.side17699,Group229.side17699_sound⟩
def t17700 : Card gx false := ⟨Group229.side17700,Group229.side17700_sound⟩
def t17701 : Card gx false := ⟨Group229.side17701,Group229.side17701_sound⟩
def t17702 : Card gx false := ⟨Group229.side17702,Group229.side17702_sound⟩
def t17703 : Card gx false := ⟨Group229.side17703,Group229.side17703_sound⟩
def t17704 : Card gx false := ⟨Group229.side17704,Group229.side17704_sound⟩
def t17705 : Card gx false := ⟨Group229.side17705,Group229.side17705_sound⟩
def t17706 : Card gx false := ⟨Group229.side17706,Group229.side17706_sound⟩
def t17707 : Card gx false := ⟨Group229.side17707,Group229.side17707_sound⟩
def t17708 : Card gx false := ⟨Group229.side17708,Group229.side17708_sound⟩
def t17709 : Card gx false := ⟨Group229.side17709,Group229.side17709_sound⟩
def t17710 : Card gx false := ⟨Group229.side17710,Group229.side17710_sound⟩
def t17711 : Card gx false := ⟨Group229.side17711,Group229.side17711_sound⟩
def t17712 : Card gx false := ⟨Group229.side17712,Group229.side17712_sound⟩
def t17713 : Card gx false := ⟨Group229.side17713,Group229.side17713_sound⟩
def t17714 : Card gx false := ⟨Group229.side17714,Group229.side17714_sound⟩
def t17715 : Card gx false := ⟨Group229.side17715,Group229.side17715_sound⟩
def t17716 : Card gx false := ⟨Group229.side17716,Group229.side17716_sound⟩
def t17717 : Card gx false := ⟨Group229.side17717,Group229.side17717_sound⟩
def t17718 : Card gx false := ⟨Group229.side17718,Group229.side17718_sound⟩
def t17719 : Card gx false := ⟨Group229.side17719,Group229.side17719_sound⟩
def t17720 : Card gx false := ⟨Group229.side17720,Group229.side17720_sound⟩
def t17721 : Card gx false := ⟨Group229.side17721,Group229.side17721_sound⟩
def t17722 : Card gx false := ⟨Group229.side17722,Group229.side17722_sound⟩
def t17723 : Card gx false := ⟨Group229.side17723,Group229.side17723_sound⟩
def t17724 : Card gx false := ⟨Group229.side17724,Group229.side17724_sound⟩
def t17725 : Card gx false := ⟨Group229.side17725,Group229.side17725_sound⟩
def t17726 : Card gx false := ⟨Group229.side17726,Group229.side17726_sound⟩
def t17727 : Card gy true := ⟨Group229.side17727,Group229.side17727_sound⟩
def t17728 : Card gx false := ⟨Group229.side17728,Group229.side17728_sound⟩
def t17729 : Card gx false := ⟨Group229.side17729,Group229.side17729_sound⟩
def t17730 : Card gx false := ⟨Group229.side17730,Group229.side17730_sound⟩
def t17731 : Card gy true := ⟨Group229.side17731,Group229.side17731_sound⟩
def t17732 : Card gx false := ⟨Group229.side17732,Group229.side17732_sound⟩
def t17733 : Card gx false := ⟨Group229.side17733,Group229.side17733_sound⟩
def t17734 : Card gx false := ⟨Group229.side17734,Group229.side17734_sound⟩
def t17735 : Card gy true := ⟨Group229.side17735,Group229.side17735_sound⟩
def t17736 : Card gx false := ⟨Group229.side17736,Group229.side17736_sound⟩
def t17737 : Card gx false := ⟨Group229.side17737,Group229.side17737_sound⟩
def t17738 : Card gx false := ⟨Group229.side17738,Group229.side17738_sound⟩
def t17739 : Card gx false := ⟨Group229.side17739,Group229.side17739_sound⟩
def t17740 : Card gx false := ⟨Group229.side17740,Group229.side17740_sound⟩
def t17741 : Card gx false := ⟨Group229.side17741,Group229.side17741_sound⟩
def t17742 : Card gx false := ⟨Group229.side17742,Group229.side17742_sound⟩
def t17743 : Card gx false := ⟨Group229.side17743,Group229.side17743_sound⟩
def t17744 : Card gx false := ⟨Group229.side17744,Group229.side17744_sound⟩
def t17745 : Card gx false := ⟨Group229.side17745,Group229.side17745_sound⟩
def t17746 : Card gx false := ⟨Group229.side17746,Group229.side17746_sound⟩
def t17747 : Card gx false := ⟨Group229.side17747,Group229.side17747_sound⟩
def t17748 : Card gx false := ⟨Group229.side17748,Group229.side17748_sound⟩
def t17749 : Card gx false := ⟨Group229.side17749,Group229.side17749_sound⟩
def t17750 : Card gy true := ⟨Group229.side17750,Group229.side17750_sound⟩
def t17751 : Card gy true := ⟨Group229.side17751,Group229.side17751_sound⟩
def t17752 : Card gx false := ⟨Group229.side17752,Group229.side17752_sound⟩
def t17753 : Card gx false := ⟨Group229.side17753,Group229.side17753_sound⟩
def t17754 : Card gx false := ⟨Group229.side17754,Group229.side17754_sound⟩
def t17755 : Card gx false := ⟨Group229.side17755,Group229.side17755_sound⟩
def t17756 : Card gx false := ⟨Group229.side17756,Group229.side17756_sound⟩
def t17757 : Card gx false := ⟨Group229.side17757,Group229.side17757_sound⟩
def t17758 : Card gx false := ⟨Group229.side17758,Group229.side17758_sound⟩
def t17759 : Card gx false := ⟨Group229.side17759,Group229.side17759_sound⟩
def t17760 : Card gx false := ⟨Group229.side17760,Group229.side17760_sound⟩
def t17761 : Card gx false := ⟨Group229.side17761,Group229.side17761_sound⟩
def t17762 : Card gx false := ⟨Group229.side17762,Group229.side17762_sound⟩
def t17763 : Card gx false := ⟨Group229.side17763,Group229.side17763_sound⟩
def t17764 : Card gx false := ⟨Group229.side17764,Group229.side17764_sound⟩
def t17765 : Card gx false := ⟨Group229.side17765,Group229.side17765_sound⟩
def t17766 : Card gx false := ⟨Group229.side17766,Group229.side17766_sound⟩
def t17767 : Card gx false := ⟨Group229.side17767,Group229.side17767_sound⟩
def t17768 : Card gx false := ⟨Group229.side17768,Group229.side17768_sound⟩
def t17769 : Card gx false := ⟨Group229.side17769,Group229.side17769_sound⟩
def t17770 : Card gx false := ⟨Group229.side17770,Group229.side17770_sound⟩
def t17771 : Card gx false := ⟨Group229.side17771,Group229.side17771_sound⟩
def t17772 : Card gx false := ⟨Group229.side17772,Group229.side17772_sound⟩
def t17773 : Card gx false := ⟨Group229.side17773,Group229.side17773_sound⟩
def t17774 : Card gx false := ⟨Group229.side17774,Group229.side17774_sound⟩
def t17775 : Card gx false := ⟨Group229.side17775,Group229.side17775_sound⟩
def t17776 : Card gx false := ⟨Group229.side17776,Group229.side17776_sound⟩
def t17777 : Card gx false := ⟨Group229.side17777,Group229.side17777_sound⟩
def t17778 : Card gx false := ⟨Group229.side17778,Group229.side17778_sound⟩
def t17779 : Card gx false := ⟨Group229.side17779,Group229.side17779_sound⟩
def t17780 : Card gy true := ⟨Group229.side17780,Group229.side17780_sound⟩
def t17781 : Card gy true := ⟨Group229.side17781,Group229.side17781_sound⟩
def t17782 : Card gy true := ⟨Group229.side17782,Group229.side17782_sound⟩
def t17783 : Card gy true := ⟨Group229.side17783,Group229.side17783_sound⟩
def t17784 : Card gy true := ⟨Group229.side17784,Group229.side17784_sound⟩
def t17785 : Card gy true := ⟨Group229.side17785,Group229.side17785_sound⟩
def t17786 : Card gx false := ⟨Group229.side17786,Group229.side17786_sound⟩
def t17787 : Card gx false := ⟨Group229.side17787,Group229.side17787_sound⟩
def t17788 : Card gx false := ⟨Group229.side17788,Group229.side17788_sound⟩
def t17789 : Card gx false := ⟨Group229.side17789,Group229.side17789_sound⟩
def t17790 : Card gx false := ⟨Group229.side17790,Group229.side17790_sound⟩
def t17791 : Card gx false := ⟨Group229.side17791,Group229.side17791_sound⟩
def t17792 : Card gx false := ⟨Group229.side17792,Group229.side17792_sound⟩
def t17793 : Card gx false := ⟨Group230.side17793,Group230.side17793_sound⟩
def t17794 : Card gx false := ⟨Group230.side17794,Group230.side17794_sound⟩
def t17795 : Card gx false := ⟨Group230.side17795,Group230.side17795_sound⟩
def t17796 : Card gx false := ⟨Group230.side17796,Group230.side17796_sound⟩
def t17797 : Card gx false := ⟨Group230.side17797,Group230.side17797_sound⟩
def t17798 : Card gx false := ⟨Group230.side17798,Group230.side17798_sound⟩
def t17799 : Card gx false := ⟨Group230.side17799,Group230.side17799_sound⟩
def t17800 : Card gy true := ⟨Group230.side17800,Group230.side17800_sound⟩
def t17801 : Card gy true := ⟨Group230.side17801,Group230.side17801_sound⟩
def t17802 : Card gy true := ⟨Group230.side17802,Group230.side17802_sound⟩
def t17803 : Card gx false := ⟨Group230.side17803,Group230.side17803_sound⟩
def t17804 : Card gx false := ⟨Group230.side17804,Group230.side17804_sound⟩
def t17805 : Card gx false := ⟨Group230.side17805,Group230.side17805_sound⟩
def t17806 : Card gx false := ⟨Group230.side17806,Group230.side17806_sound⟩
def t17807 : Card gy true := ⟨Group230.side17807,Group230.side17807_sound⟩
def t17808 : Card gx false := ⟨Group230.side17808,Group230.side17808_sound⟩
def t17809 : Card gx false := ⟨Group230.side17809,Group230.side17809_sound⟩
def t17810 : Card gx false := ⟨Group230.side17810,Group230.side17810_sound⟩
def t17811 : Card gx false := ⟨Group230.side17811,Group230.side17811_sound⟩
def t17812 : Card gy true := ⟨Group230.side17812,Group230.side17812_sound⟩
def t17813 : Card gx false := ⟨Group230.side17813,Group230.side17813_sound⟩
def t17814 : Card gx false := ⟨Group230.side17814,Group230.side17814_sound⟩
def t17815 : Card gx false := ⟨Group230.side17815,Group230.side17815_sound⟩
def t17816 : Card gx false := ⟨Group230.side17816,Group230.side17816_sound⟩
def t17817 : Card gx false := ⟨Group230.side17817,Group230.side17817_sound⟩
def t17818 : Card gx false := ⟨Group230.side17818,Group230.side17818_sound⟩
def t17819 : Card gx false := ⟨Group230.side17819,Group230.side17819_sound⟩
def t17820 : Card gx false := ⟨Group230.side17820,Group230.side17820_sound⟩
def t17821 : Card gx false := ⟨Group230.side17821,Group230.side17821_sound⟩
def t17822 : Card gx false := ⟨Group230.side17822,Group230.side17822_sound⟩
def t17823 : Card gy true := ⟨Group230.side17823,Group230.side17823_sound⟩
def t17824 : Card gy true := ⟨Group230.side17824,Group230.side17824_sound⟩
def t17825 : Card gy true := ⟨Group230.side17825,Group230.side17825_sound⟩
def t17826 : Card gy true := ⟨Group230.side17826,Group230.side17826_sound⟩
def t17827 : Card gx false := ⟨Group230.side17827,Group230.side17827_sound⟩
def t17828 : Card gx false := ⟨Group230.side17828,Group230.side17828_sound⟩
def t17829 : Card gx false := ⟨Group230.side17829,Group230.side17829_sound⟩
def t17830 : Card gx false := ⟨Group230.side17830,Group230.side17830_sound⟩
def t17831 : Card gx false := ⟨Group230.side17831,Group230.side17831_sound⟩
def t17832 : Card gx false := ⟨Group230.side17832,Group230.side17832_sound⟩
def t17833 : Card gy true := ⟨Group230.side17833,Group230.side17833_sound⟩
def t17834 : Card gy true := ⟨Group230.side17834,Group230.side17834_sound⟩
def t17835 : Card gx false := ⟨Group230.side17835,Group230.side17835_sound⟩
def t17836 : Card gx false := ⟨Group230.side17836,Group230.side17836_sound⟩
def t17837 : Card gx false := ⟨Group230.side17837,Group230.side17837_sound⟩
def t17838 : Card gx false := ⟨Group230.side17838,Group230.side17838_sound⟩
def t17839 : Card gx false := ⟨Group230.side17839,Group230.side17839_sound⟩
def t17840 : Card gx false := ⟨Group230.side17840,Group230.side17840_sound⟩
def t17841 : Card gx false := ⟨Group230.side17841,Group230.side17841_sound⟩
def t17842 : Card gx false := ⟨Group230.side17842,Group230.side17842_sound⟩
def t17843 : Card gx false := ⟨Group230.side17843,Group230.side17843_sound⟩
def t17844 : Card gx false := ⟨Group230.side17844,Group230.side17844_sound⟩
def t17845 : Card gy true := ⟨Group230.side17845,Group230.side17845_sound⟩
def t17846 : Card gx false := ⟨Group230.side17846,Group230.side17846_sound⟩
def t17847 : Card gx false := ⟨Group230.side17847,Group230.side17847_sound⟩
def t17848 : Card gx false := ⟨Group230.side17848,Group230.side17848_sound⟩
def t17849 : Card gx false := ⟨Group230.side17849,Group230.side17849_sound⟩
def t17850 : Card gx false := ⟨Group230.side17850,Group230.side17850_sound⟩
def t17851 : Card gx false := ⟨Group230.side17851,Group230.side17851_sound⟩
def t17852 : Card gx false := ⟨Group230.side17852,Group230.side17852_sound⟩
def t17853 : Card gx false := ⟨Group230.side17853,Group230.side17853_sound⟩
def t17854 : Card gx false := ⟨Group230.side17854,Group230.side17854_sound⟩
def t17855 : Card gx false := ⟨Group230.side17855,Group230.side17855_sound⟩
def t17856 : Card gy true := ⟨Group230.side17856,Group230.side17856_sound⟩
def t17857 : Card gx false := ⟨Group230.side17857,Group230.side17857_sound⟩
def t17858 : Card gx false := ⟨Group231.side17858,Group231.side17858_sound⟩
def t17859 : Card gx false := ⟨Group231.side17859,Group231.side17859_sound⟩
def t17860 : Card gx false := ⟨Group231.side17860,Group231.side17860_sound⟩
def t17861 : Card gx false := ⟨Group231.side17861,Group231.side17861_sound⟩
def t17862 : Card gx false := ⟨Group231.side17862,Group231.side17862_sound⟩
def t17863 : Card gx false := ⟨Group231.side17863,Group231.side17863_sound⟩
def t17864 : Card gx false := ⟨Group231.side17864,Group231.side17864_sound⟩
def t17865 : Card gx false := ⟨Group231.side17865,Group231.side17865_sound⟩
def t17866 : Card gx false := ⟨Group231.side17866,Group231.side17866_sound⟩
def t17867 : Card gx false := ⟨Group231.side17867,Group231.side17867_sound⟩
def t17868 : Card gx false := ⟨Group231.side17868,Group231.side17868_sound⟩
def t17869 : Card gx false := ⟨Group231.side17869,Group231.side17869_sound⟩
def t17870 : Card gx false := ⟨Group231.side17870,Group231.side17870_sound⟩
def t17871 : Card gx false := ⟨Group231.side17871,Group231.side17871_sound⟩
def t17872 : Card gx false := ⟨Group231.side17872,Group231.side17872_sound⟩
def t17873 : Card gx false := ⟨Group231.side17873,Group231.side17873_sound⟩
def t17874 : Card gx false := ⟨Group231.side17874,Group231.side17874_sound⟩
def t17875 : Card gx false := ⟨Group231.side17875,Group231.side17875_sound⟩
def t17876 : Card gx false := ⟨Group231.side17876,Group231.side17876_sound⟩
def t17877 : Card gx false := ⟨Group231.side17877,Group231.side17877_sound⟩
def t17878 : Card gx false := ⟨Group231.side17878,Group231.side17878_sound⟩
def t17879 : Card gx false := ⟨Group231.side17879,Group231.side17879_sound⟩
def t17880 : Card gx false := ⟨Group231.side17880,Group231.side17880_sound⟩
def t17881 : Card gx false := ⟨Group231.side17881,Group231.side17881_sound⟩
def t17882 : Card gx false := ⟨Group231.side17882,Group231.side17882_sound⟩
def t17883 : Card gx false := ⟨Group231.side17883,Group231.side17883_sound⟩
def t17884 : Card gx false := ⟨Group231.side17884,Group231.side17884_sound⟩
def t17885 : Card gy true := ⟨Group231.side17885,Group231.side17885_sound⟩
def t17886 : Card gy true := ⟨Group231.side17886,Group231.side17886_sound⟩
def t17887 : Card gx false := ⟨Group231.side17887,Group231.side17887_sound⟩
def t17888 : Card gx false := ⟨Group231.side17888,Group231.side17888_sound⟩
def t17889 : Card gx false := ⟨Group231.side17889,Group231.side17889_sound⟩
def t17890 : Card gx false := ⟨Group231.side17890,Group231.side17890_sound⟩
def t17891 : Card gx false := ⟨Group231.side17891,Group231.side17891_sound⟩
def t17892 : Card gx false := ⟨Group231.side17892,Group231.side17892_sound⟩
def t17893 : Card gx false := ⟨Group231.side17893,Group231.side17893_sound⟩
def t17894 : Card gx false := ⟨Group231.side17894,Group231.side17894_sound⟩
def t17895 : Card gy true := ⟨Group231.side17895,Group231.side17895_sound⟩
def t17896 : Card gy true := ⟨Group231.side17896,Group231.side17896_sound⟩
def t17897 : Card gx false := ⟨Group231.side17897,Group231.side17897_sound⟩
def t17898 : Card gx false := ⟨Group231.side17898,Group231.side17898_sound⟩
def t17899 : Card gx false := ⟨Group231.side17899,Group231.side17899_sound⟩
def t17900 : Card gx false := ⟨Group231.side17900,Group231.side17900_sound⟩
def t17901 : Card gx false := ⟨Group231.side17901,Group231.side17901_sound⟩
def t17902 : Card gx false := ⟨Group231.side17902,Group231.side17902_sound⟩
def t17903 : Card gx false := ⟨Group231.side17903,Group231.side17903_sound⟩
def t17904 : Card gx false := ⟨Group231.side17904,Group231.side17904_sound⟩
def t17905 : Card gx false := ⟨Group231.side17905,Group231.side17905_sound⟩
def t17906 : Card gx false := ⟨Group231.side17906,Group231.side17906_sound⟩
def t17907 : Card gx false := ⟨Group231.side17907,Group231.side17907_sound⟩
def t17908 : Card gx false := ⟨Group231.side17908,Group231.side17908_sound⟩
def t17909 : Card gx false := ⟨Group231.side17909,Group231.side17909_sound⟩
def t17910 : Card gx false := ⟨Group231.side17910,Group231.side17910_sound⟩
def t17911 : Card gx false := ⟨Group232.side17911,Group232.side17911_sound⟩
def t17912 : Card gx false := ⟨Group232.side17912,Group232.side17912_sound⟩
def t17913 : Card gx false := ⟨Group232.side17913,Group232.side17913_sound⟩
def t17914 : Card gx false := ⟨Group232.side17914,Group232.side17914_sound⟩
def t17915 : Card gx false := ⟨Group232.side17915,Group232.side17915_sound⟩
def t17916 : Card gx false := ⟨Group232.side17916,Group232.side17916_sound⟩
def t17917 : Card gx false := ⟨Group232.side17917,Group232.side17917_sound⟩
def t17918 : Card gx false := ⟨Group232.side17918,Group232.side17918_sound⟩
def t17919 : Card gx false := ⟨Group232.side17919,Group232.side17919_sound⟩
def t17920 : Card gx false := ⟨Group232.side17920,Group232.side17920_sound⟩
def t17921 : Card gx false := ⟨Group232.side17921,Group232.side17921_sound⟩
def t17922 : Card gx false := ⟨Group232.side17922,Group232.side17922_sound⟩
def t17923 : Card gx false := ⟨Group232.side17923,Group232.side17923_sound⟩
def t17924 : Card gx false := ⟨Group232.side17924,Group232.side17924_sound⟩
def t17925 : Card gx false := ⟨Group232.side17925,Group232.side17925_sound⟩
def t17926 : Card gx false := ⟨Group232.side17926,Group232.side17926_sound⟩
def t17927 : Card gx false := ⟨Group232.side17927,Group232.side17927_sound⟩
def t17928 : Card gx false := ⟨Group232.side17928,Group232.side17928_sound⟩
def t17929 : Card gx false := ⟨Group232.side17929,Group232.side17929_sound⟩
def t17930 : Card gx false := ⟨Group232.side17930,Group232.side17930_sound⟩
def t17931 : Card gx false := ⟨Group232.side17931,Group232.side17931_sound⟩
def t17932 : Card gx false := ⟨Group232.side17932,Group232.side17932_sound⟩
def t17933 : Card gx false := ⟨Group232.side17933,Group232.side17933_sound⟩
def t17934 : Card gx false := ⟨Group232.side17934,Group232.side17934_sound⟩
def t17935 : Card gx false := ⟨Group232.side17935,Group232.side17935_sound⟩
def t17936 : Card gx false := ⟨Group232.side17936,Group232.side17936_sound⟩
def t17937 : Card gx false := ⟨Group232.side17937,Group232.side17937_sound⟩
def t17938 : Card gx false := ⟨Group232.side17938,Group232.side17938_sound⟩
def t17939 : Card gx false := ⟨Group232.side17939,Group232.side17939_sound⟩
def t17940 : Card gx false := ⟨Group232.side17940,Group232.side17940_sound⟩
def t17941 : Card gx false := ⟨Group232.side17941,Group232.side17941_sound⟩
def t17942 : Card gx false := ⟨Group232.side17942,Group232.side17942_sound⟩
def t17943 : Card gx false := ⟨Group232.side17943,Group232.side17943_sound⟩
def t17944 : Card gx false := ⟨Group232.side17944,Group232.side17944_sound⟩
def t17945 : Card gx false := ⟨Group232.side17945,Group232.side17945_sound⟩
def t17946 : Card gx false := ⟨Group232.side17946,Group232.side17946_sound⟩
def t17947 : Card gx false := ⟨Group232.side17947,Group232.side17947_sound⟩
def t17948 : Card gx false := ⟨Group232.side17948,Group232.side17948_sound⟩
def t17949 : Card gx false := ⟨Group232.side17949,Group232.side17949_sound⟩
def t17950 : Card gx false := ⟨Group232.side17950,Group232.side17950_sound⟩
def t17951 : Card gx false := ⟨Group232.side17951,Group232.side17951_sound⟩
def t17952 : Card gx false := ⟨Group232.side17952,Group232.side17952_sound⟩
def t17953 : Card gx false := ⟨Group232.side17953,Group232.side17953_sound⟩
def t17954 : Card gx false := ⟨Group232.side17954,Group232.side17954_sound⟩
def t17955 : Card gx false := ⟨Group232.side17955,Group232.side17955_sound⟩
def t17956 : Card gx false := ⟨Group232.side17956,Group232.side17956_sound⟩
def t17957 : Card gx false := ⟨Group232.side17957,Group232.side17957_sound⟩
def t17958 : Card gx false := ⟨Group232.side17958,Group232.side17958_sound⟩
def t17959 : Card gx false := ⟨Group232.side17959,Group232.side17959_sound⟩
def t17960 : Card gx false := ⟨Group232.side17960,Group232.side17960_sound⟩
def t17961 : Card gx false := ⟨Group232.side17961,Group232.side17961_sound⟩
def t17962 : Card gx false := ⟨Group232.side17962,Group232.side17962_sound⟩
def t17963 : Card gx false := ⟨Group232.side17963,Group232.side17963_sound⟩
def t17964 : Card gx false := ⟨Group232.side17964,Group232.side17964_sound⟩
def t17965 : Card gx false := ⟨Group232.side17965,Group232.side17965_sound⟩
def t17966 : Card gx false := ⟨Group232.side17966,Group232.side17966_sound⟩
def t17967 : Card gx false := ⟨Group232.side17967,Group232.side17967_sound⟩
def t17968 : Card gx false := ⟨Group232.side17968,Group232.side17968_sound⟩
def t17969 : Card gx false := ⟨Group232.side17969,Group232.side17969_sound⟩
def t17970 : Card gx false := ⟨Group232.side17970,Group232.side17970_sound⟩
def t17971 : Card gx false := ⟨Group232.side17971,Group232.side17971_sound⟩
def t17972 : Card gx false := ⟨Group232.side17972,Group232.side17972_sound⟩
def t17973 : Card gx false := ⟨Group233.side17973,Group233.side17973_sound⟩
def t17974 : Card gx false := ⟨Group233.side17974,Group233.side17974_sound⟩
def t17975 : Card gx false := ⟨Group233.side17975,Group233.side17975_sound⟩
def t17976 : Card gy true := ⟨Group233.side17976,Group233.side17976_sound⟩
def t17977 : Card gy true := ⟨Group233.side17977,Group233.side17977_sound⟩
def t17978 : Card gy true := ⟨Group233.side17978,Group233.side17978_sound⟩
def t17979 : Card gx false := ⟨Group233.side17979,Group233.side17979_sound⟩
def t17980 : Card gx false := ⟨Group233.side17980,Group233.side17980_sound⟩
def t17981 : Card gx false := ⟨Group233.side17981,Group233.side17981_sound⟩
def t17982 : Card gy true := ⟨Group233.side17982,Group233.side17982_sound⟩
def t17983 : Card gx false := ⟨Group233.side17983,Group233.side17983_sound⟩
def t17984 : Card gy true := ⟨Group233.side17984,Group233.side17984_sound⟩
def t17985 : Card gx false := ⟨Group233.side17985,Group233.side17985_sound⟩
def t17986 : Card gx false := ⟨Group233.side17986,Group233.side17986_sound⟩
def t17987 : Card gy true := ⟨Group233.side17987,Group233.side17987_sound⟩
def t17988 : Card gy true := ⟨Group233.side17988,Group233.side17988_sound⟩
def t17989 : Card gx false := ⟨Group233.side17989,Group233.side17989_sound⟩
def t17990 : Card gx false := ⟨Group233.side17990,Group233.side17990_sound⟩
def t17991 : Card gx false := ⟨Group233.side17991,Group233.side17991_sound⟩
def t17992 : Card gx false := ⟨Group233.side17992,Group233.side17992_sound⟩
def t17993 : Card gx false := ⟨Group233.side17993,Group233.side17993_sound⟩
def t17994 : Card gx false := ⟨Group233.side17994,Group233.side17994_sound⟩
def t17995 : Card gx false := ⟨Group233.side17995,Group233.side17995_sound⟩
def t17996 : Card gx false := ⟨Group233.side17996,Group233.side17996_sound⟩
def t17997 : Card gx false := ⟨Group233.side17997,Group233.side17997_sound⟩
def t17998 : Card gx false := ⟨Group233.side17998,Group233.side17998_sound⟩
def t17999 : Card gy true := ⟨Group233.side17999,Group233.side17999_sound⟩
def t18000 : Card gy true := ⟨Group233.side18000,Group233.side18000_sound⟩
def t18001 : Card gx false := ⟨Group233.side18001,Group233.side18001_sound⟩
def t18002 : Card gx false := ⟨Group233.side18002,Group233.side18002_sound⟩
def t18003 : Card gy true := ⟨Group233.side18003,Group233.side18003_sound⟩
def t18004 : Card gy true := ⟨Group233.side18004,Group233.side18004_sound⟩
def t18005 : Card gx false := ⟨Group233.side18005,Group233.side18005_sound⟩
def t18006 : Card gx false := ⟨Group233.side18006,Group233.side18006_sound⟩
def t18007 : Card gx false := ⟨Group233.side18007,Group233.side18007_sound⟩
def t18008 : Card gx false := ⟨Group233.side18008,Group233.side18008_sound⟩
def t18009 : Card gy true := ⟨Group233.side18009,Group233.side18009_sound⟩
def t18010 : Card gy true := ⟨Group233.side18010,Group233.side18010_sound⟩
def t18011 : Card gx false := ⟨Group233.side18011,Group233.side18011_sound⟩
def t18012 : Card gx false := ⟨Group233.side18012,Group233.side18012_sound⟩
def t18013 : Card gy true := ⟨Group233.side18013,Group233.side18013_sound⟩
def t18014 : Card gy true := ⟨Group233.side18014,Group233.side18014_sound⟩
def t18015 : Card gx false := ⟨Group233.side18015,Group233.side18015_sound⟩
def t18016 : Card gx false := ⟨Group233.side18016,Group233.side18016_sound⟩
def t18017 : Card gx false := ⟨Group233.side18017,Group233.side18017_sound⟩
def t18018 : Card gx false := ⟨Group233.side18018,Group233.side18018_sound⟩
def t18019 : Card gx false := ⟨Group233.side18019,Group233.side18019_sound⟩
def t18020 : Card gx false := ⟨Group233.side18020,Group233.side18020_sound⟩
def t18021 : Card gx false := ⟨Group233.side18021,Group233.side18021_sound⟩
def t18022 : Card gx false := ⟨Group233.side18022,Group233.side18022_sound⟩
def t18023 : Card gx false := ⟨Group233.side18023,Group233.side18023_sound⟩
def t18024 : Card gx false := ⟨Group233.side18024,Group233.side18024_sound⟩
def t18025 : Card gx false := ⟨Group233.side18025,Group233.side18025_sound⟩
def t18026 : Card gx false := ⟨Group233.side18026,Group233.side18026_sound⟩
def t18027 : Card gx false := ⟨Group233.side18027,Group233.side18027_sound⟩
def t18028 : Card gx false := ⟨Group233.side18028,Group233.side18028_sound⟩
def t18029 : Card gx false := ⟨Group233.side18029,Group233.side18029_sound⟩
def t18030 : Card gx false := ⟨Group233.side18030,Group233.side18030_sound⟩
def t18031 : Card gx false := ⟨Group233.side18031,Group233.side18031_sound⟩
def t18032 : Card gx false := ⟨Group233.side18032,Group233.side18032_sound⟩
def t18033 : Card gx false := ⟨Group233.side18033,Group233.side18033_sound⟩
def t18034 : Card gx false := ⟨Group234.side18034,Group234.side18034_sound⟩
def t18035 : Card gx false := ⟨Group234.side18035,Group234.side18035_sound⟩
def t18036 : Card gy true := ⟨Group234.side18036,Group234.side18036_sound⟩
def t18037 : Card gy true := ⟨Group234.side18037,Group234.side18037_sound⟩
def t18038 : Card gy true := ⟨Group234.side18038,Group234.side18038_sound⟩
def t18039 : Card gy true := ⟨Group234.side18039,Group234.side18039_sound⟩
def t18040 : Card gx false := ⟨Group234.side18040,Group234.side18040_sound⟩
def t18041 : Card gx false := ⟨Group234.side18041,Group234.side18041_sound⟩
def t18042 : Card gx false := ⟨Group234.side18042,Group234.side18042_sound⟩
def t18043 : Card gx false := ⟨Group234.side18043,Group234.side18043_sound⟩
def t18044 : Card gx false := ⟨Group234.side18044,Group234.side18044_sound⟩
def t18045 : Card gx false := ⟨Group234.side18045,Group234.side18045_sound⟩
def t18046 : Card gx false := ⟨Group234.side18046,Group234.side18046_sound⟩
def t18047 : Card gx false := ⟨Group234.side18047,Group234.side18047_sound⟩
def t18048 : Card gx false := ⟨Group234.side18048,Group234.side18048_sound⟩
def t18049 : Card gx false := ⟨Group234.side18049,Group234.side18049_sound⟩
def t18050 : Card gx false := ⟨Group234.side18050,Group234.side18050_sound⟩
def t18051 : Card gx false := ⟨Group234.side18051,Group234.side18051_sound⟩
def t18052 : Card gx false := ⟨Group234.side18052,Group234.side18052_sound⟩
def t18053 : Card gx false := ⟨Group234.side18053,Group234.side18053_sound⟩
def t18054 : Card gx false := ⟨Group234.side18054,Group234.side18054_sound⟩
def t18055 : Card gx false := ⟨Group234.side18055,Group234.side18055_sound⟩
def t18056 : Card gx false := ⟨Group234.side18056,Group234.side18056_sound⟩
def t18057 : Card gx false := ⟨Group234.side18057,Group234.side18057_sound⟩
def t18058 : Card gx false := ⟨Group234.side18058,Group234.side18058_sound⟩
def t18059 : Card gx false := ⟨Group234.side18059,Group234.side18059_sound⟩
def t18060 : Card gx false := ⟨Group234.side18060,Group234.side18060_sound⟩
def t18061 : Card gx false := ⟨Group234.side18061,Group234.side18061_sound⟩
def t18062 : Card gx false := ⟨Group234.side18062,Group234.side18062_sound⟩
def t18063 : Card gy true := ⟨Group234.side18063,Group234.side18063_sound⟩
def t18064 : Card gy true := ⟨Group234.side18064,Group234.side18064_sound⟩
def t18065 : Card gx false := ⟨Group234.side18065,Group234.side18065_sound⟩
def t18066 : Card gx false := ⟨Group234.side18066,Group234.side18066_sound⟩
def t18067 : Card gx false := ⟨Group234.side18067,Group234.side18067_sound⟩
def t18068 : Card gx false := ⟨Group234.side18068,Group234.side18068_sound⟩
def t18069 : Card gx false := ⟨Group234.side18069,Group234.side18069_sound⟩
def t18070 : Card gx false := ⟨Group234.side18070,Group234.side18070_sound⟩
def t18071 : Card gx false := ⟨Group234.side18071,Group234.side18071_sound⟩
def t18072 : Card gx false := ⟨Group234.side18072,Group234.side18072_sound⟩
def t18073 : Card gx false := ⟨Group234.side18073,Group234.side18073_sound⟩
def t18074 : Card gx false := ⟨Group234.side18074,Group234.side18074_sound⟩
def t18075 : Card gy true := ⟨Group234.side18075,Group234.side18075_sound⟩
def t18076 : Card gy true := ⟨Group234.side18076,Group234.side18076_sound⟩
def t18077 : Card gx false := ⟨Group234.side18077,Group234.side18077_sound⟩
def t18078 : Card gx false := ⟨Group234.side18078,Group234.side18078_sound⟩
def t18079 : Card gx false := ⟨Group234.side18079,Group234.side18079_sound⟩
def t18080 : Card gx false := ⟨Group234.side18080,Group234.side18080_sound⟩
def t18081 : Card gx false := ⟨Group234.side18081,Group234.side18081_sound⟩
def t18082 : Card gx false := ⟨Group234.side18082,Group234.side18082_sound⟩
def t18083 : Card gy true := ⟨Group234.side18083,Group234.side18083_sound⟩
def t18084 : Card gy true := ⟨Group234.side18084,Group234.side18084_sound⟩
def t18085 : Card gx false := ⟨Group234.side18085,Group234.side18085_sound⟩
def t18086 : Card gx false := ⟨Group234.side18086,Group234.side18086_sound⟩
def t18087 : Card gx false := ⟨Group234.side18087,Group234.side18087_sound⟩
def t18088 : Card gx false := ⟨Group234.side18088,Group234.side18088_sound⟩
def t18089 : Card gx false := ⟨Group234.side18089,Group234.side18089_sound⟩
def t18090 : Card gx false := ⟨Group234.side18090,Group234.side18090_sound⟩
def t18091 : Card gy true := ⟨Group234.side18091,Group234.side18091_sound⟩
def t18092 : Card gy true := ⟨Group234.side18092,Group234.side18092_sound⟩
def t18093 : Card gx false := ⟨Group234.side18093,Group234.side18093_sound⟩
def t18094 : Card gx false := ⟨Group234.side18094,Group234.side18094_sound⟩
def t18095 : Card gx false := ⟨Group235.side18095,Group235.side18095_sound⟩
def t18096 : Card gx false := ⟨Group235.side18096,Group235.side18096_sound⟩
def t18097 : Card gx false := ⟨Group235.side18097,Group235.side18097_sound⟩
def t18098 : Card gx false := ⟨Group235.side18098,Group235.side18098_sound⟩
def t18099 : Card gy true := ⟨Group235.side18099,Group235.side18099_sound⟩
def t18100 : Card gy true := ⟨Group235.side18100,Group235.side18100_sound⟩
def t18101 : Card gx false := ⟨Group235.side18101,Group235.side18101_sound⟩
def t18102 : Card gx false := ⟨Group235.side18102,Group235.side18102_sound⟩
def t18103 : Card gx false := ⟨Group235.side18103,Group235.side18103_sound⟩
def t18104 : Card gx false := ⟨Group235.side18104,Group235.side18104_sound⟩
def t18105 : Card gx false := ⟨Group235.side18105,Group235.side18105_sound⟩
def t18106 : Card gx false := ⟨Group235.side18106,Group235.side18106_sound⟩
def t18107 : Card gx false := ⟨Group235.side18107,Group235.side18107_sound⟩
def t18108 : Card gx false := ⟨Group235.side18108,Group235.side18108_sound⟩
def t18109 : Card gx false := ⟨Group235.side18109,Group235.side18109_sound⟩
def t18110 : Card gx false := ⟨Group235.side18110,Group235.side18110_sound⟩
def t18111 : Card gx false := ⟨Group235.side18111,Group235.side18111_sound⟩
def t18112 : Card gx false := ⟨Group235.side18112,Group235.side18112_sound⟩
def t18113 : Card gx false := ⟨Group235.side18113,Group235.side18113_sound⟩
def t18114 : Card gx false := ⟨Group235.side18114,Group235.side18114_sound⟩
def t18115 : Card gx false := ⟨Group235.side18115,Group235.side18115_sound⟩
def t18116 : Card gx false := ⟨Group235.side18116,Group235.side18116_sound⟩
def t18117 : Card gx false := ⟨Group235.side18117,Group235.side18117_sound⟩
def t18118 : Card gx false := ⟨Group235.side18118,Group235.side18118_sound⟩
def t18119 : Card gx false := ⟨Group235.side18119,Group235.side18119_sound⟩
def t18120 : Card gx false := ⟨Group235.side18120,Group235.side18120_sound⟩
def t18121 : Card gx false := ⟨Group235.side18121,Group235.side18121_sound⟩
def t18122 : Card gx false := ⟨Group235.side18122,Group235.side18122_sound⟩
def t18123 : Card gx false := ⟨Group235.side18123,Group235.side18123_sound⟩
def t18124 : Card gx false := ⟨Group235.side18124,Group235.side18124_sound⟩
def t18125 : Card gx false := ⟨Group235.side18125,Group235.side18125_sound⟩
def t18126 : Card gx false := ⟨Group235.side18126,Group235.side18126_sound⟩
def t18127 : Card gy true := ⟨Group235.side18127,Group235.side18127_sound⟩
def t18128 : Card gy true := ⟨Group235.side18128,Group235.side18128_sound⟩
def t18129 : Card gx false := ⟨Group235.side18129,Group235.side18129_sound⟩
def t18130 : Card gx false := ⟨Group235.side18130,Group235.side18130_sound⟩
def t18131 : Card gy true := ⟨Group235.side18131,Group235.side18131_sound⟩
def t18132 : Card gy true := ⟨Group235.side18132,Group235.side18132_sound⟩
def t18133 : Card gx false := ⟨Group235.side18133,Group235.side18133_sound⟩
def t18134 : Card gx false := ⟨Group235.side18134,Group235.side18134_sound⟩
def t18135 : Card gy true := ⟨Group235.side18135,Group235.side18135_sound⟩
def t18136 : Card gy true := ⟨Group235.side18136,Group235.side18136_sound⟩
def t18137 : Card gx false := ⟨Group235.side18137,Group235.side18137_sound⟩
def t18138 : Card gx false := ⟨Group235.side18138,Group235.side18138_sound⟩
def t18139 : Card gx false := ⟨Group235.side18139,Group235.side18139_sound⟩
def t18140 : Card gx false := ⟨Group235.side18140,Group235.side18140_sound⟩
def t18141 : Card gx false := ⟨Group235.side18141,Group235.side18141_sound⟩
def t18142 : Card gx false := ⟨Group235.side18142,Group235.side18142_sound⟩
def t18143 : Card gx false := ⟨Group235.side18143,Group235.side18143_sound⟩
def t18144 : Card gx false := ⟨Group235.side18144,Group235.side18144_sound⟩
def t18145 : Card gx false := ⟨Group235.side18145,Group235.side18145_sound⟩
def t18146 : Card gy true := ⟨Group235.side18146,Group235.side18146_sound⟩
def t18147 : Card gy true := ⟨Group235.side18147,Group235.side18147_sound⟩
def t18148 : Card gx false := ⟨Group235.side18148,Group235.side18148_sound⟩
def t18149 : Card gx false := ⟨Group235.side18149,Group235.side18149_sound⟩
def t18150 : Card gx false := ⟨Group235.side18150,Group235.side18150_sound⟩
def t18151 : Card gx false := ⟨Group235.side18151,Group235.side18151_sound⟩
def t18152 : Card gx false := ⟨Group235.side18152,Group235.side18152_sound⟩
def t18153 : Card gx false := ⟨Group235.side18153,Group235.side18153_sound⟩
def t18154 : Card gx false := ⟨Group235.side18154,Group235.side18154_sound⟩

def tree11 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 343000000000000000000000000
(.left false 250000000000000000000000000
(.right false 171500000000000000000000000
(.stop 63 t17099 t17100)
(.stop 63 t17099 t17101))
(.right false 171500000000000000000000000
(.stop 95 t17102 t17100)
(.left false 375000000000000000000000000
(.stop 63 t17103 t17101)
(.right false 257250000000000000000000000
(.stop 63 t17104 t17105)
(.stop 63 t17104 t17106)))))
(.left false 250000000000000000000000000
(.right false 514500000000000000000000000
(.stop 95 t17099 t17107)
(.left false 125000000000000000000000000
(.stop 63 t17108 t17109)
(.stop 95 t17110 t17109)))
(.right false 514500000000000000000000000
(.left false 375000000000000000000000000
(.right true 105000000000000000000000000
(.stop 63 t17103 t17112)
(.stop 95 t17103 t17111))
(.right true 105000000000000000000000000
(.stop 95 t17104 t17112)
(.stop 95 t17104 t17111)))
(.left false 375000000000000000000000000
(.right true 105000000000000000000000000
(.stop 63 t17103 t17114)
(.stop 95 t17103 t17113))
(.right true 105000000000000000000000000
(.stop 95 t17104 t17114)
(.left true 105000000000000000000000000
(.stop 95 t17116 t17113)
(.stop 95 t17115 t17113)))))))
(.right false 343000000000000000000000000
(.left false 750000000000000000000000000
(.right false 171500000000000000000000000
(.stop 95 t17117 t17100)
(.right false 257250000000000000000000000
(.stop 95 t17117 t17105)
(.left true 105000000000000000000000000
(.stop 95 t17119 t17106)
(.stop 95 t17118 t17106))))
(.right false 171500000000000000000000000
(.stop 95 t17120 t17100)
(.right false 257250000000000000000000000
(.stop 95 t17120 t17105)
(.right true 105000000000000000000000000
(.stop 95 t17120 t17122)
(.stop 95 t17120 t17121)))))
(.left false 750000000000000000000000000
(.right false 514500000000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t17117 t17112)
(.left true 105000000000000000000000000
(.stop 95 t17119 t17111)
(.right false 428750000000000000000000000
(.stop 95 t17118 t17123)
(.stop 95 t17118 t17124))))
(.right true 105000000000000000000000000
(.stop 159 t17117 t17114)
(.left true 105000000000000000000000000
(.stop 95 t17119 t17113)
(.left false 625000000000000000000000000
(.stop 95 t17125 t17113)
(.stop 95 t17126 t17113)))))
(.right false 514500000000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t17120 t17112)
(.left true 105000000000000000000000000
(.stop 95 t17128 t17111)
(.right false 428750000000000000000000000
(.stop 95 t17127 t17123)
(.stop 95 t17127 t17124))))
(.right true 105000000000000000000000000
(.stop 127 t17120 t17114)
(.left true 105000000000000000000000000
(.stop 95 t17128 t17113)
(.right true 131250000000000000000000000
(.stop 95 t17127 t17130)
(.stop 95 t17127 t17129))))))))

theorem tree11_ok : Route.test 92 359 61472008613607 tree11 x1 y1 = true := by
  decide +kernel

def tree10 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 343000000000000000000000000
(.left false 250000000000000000000000000
(.right false 171500000000000000000000000
(.right false 85750000000000000000000000
(.stop 95 t17099 t17131)
(.left false 125000000000000000000000000
(.stop 95 t17108 t17132)
(.stop 95 t17110 t17132)))
(.right false 257250000000000000000000000
(.left false 125000000000000000000000000
(.stop 95 t17108 t17133)
(.right true 163750000000000000000000000
(.stop 63 t17110 t17134)
(.right false 214375000000000000000000000
(.stop 95 t17110 t17135)
(.stop 95 t17110 t17136))))
(.left false 125000000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17108 t17137)
(.stop 95 t17108 t17138))
(.left false 187500000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17139 t17137)
(.stop 95 t17139 t17138))
(.right true 163750000000000000000000000
(.stop 63 t17140 t17137)
(.right false 300125000000000000000000000
(.stop 95 t17140 t17141)
(.stop 127 t17140 t17142)))))))
(.right false 171500000000000000000000000
(.left false 375000000000000000000000000
(.right false 85750000000000000000000000
(.stop 95 t17103 t17131)
(.right true 163750000000000000000000000
(.stop 63 t17103 t17143)
(.stop 127 t17103 t17144)))
(.right false 85750000000000000000000000
(.stop 95 t17104 t17131)
(.right true 163750000000000000000000000
(.stop 63 t17104 t17143)
(.right false 128625000000000000000000000
(.stop 95 t17104 t17145)
(.stop 95 t17104 t17146)))))
(.right false 257250000000000000000000000
(.left false 375000000000000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17103 t17147)
(.stop 127 t17103 t17135))
(.left true 105000000000000000000000000
(.stop 127 t17150 t17151)
(.right true 163750000000000000000000000
(.stop 63 t17148 t17149)
(.stop 127 t17148 t17136))))
(.right false 214375000000000000000000000
(.left true 105000000000000000000000000
(.stop 95 t17116 t17152)
(.right true 163750000000000000000000000
(.stop 63 t17115 t17147)
(.stop 95 t17115 t17135)))
(.left true 105000000000000000000000000
(.stop 127 t17116 t17151)
(.right true 163750000000000000000000000
(.stop 63 t17115 t17149)
(.stop 127 t17115 t17136)))))
(.left false 375000000000000000000000000
(.left true 105000000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17150 t17137)
(.right false 300125000000000000000000000
(.stop 95 t17150 t17141)
(.stop 127 t17150 t17142)))
(.right true 163750000000000000000000000
(.stop 63 t17148 t17137)
(.left false 312500000000000000000000000
(.stop 159 t17153 t17138)
(.right false 300125000000000000000000000
(.stop 127 t17154 t17141)
(.stop 127 t17154 t17142)))))
(.left true 105000000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17116 t17137)
(.left true 61250000000000000000000000
(.stop 95 t17158 t17138)
(.stop 159 t17157 t17138)))
(.right true 163750000000000000000000000
(.stop 95 t17115 t17137)
(.right false 300125000000000000000000000
(.stop 159 t17115 t17141)
(.right true 193437500000000000000000000
(.stop 95 t17115 t17155)
(.stop 127 t17115 t17156)))))))))
(.right false 514500000000000000000000000
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.right false 428750000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17108 t17159)
(.stop 127 t17108 t17160))
(.left false 62500000000000000000000000
(.stop 95 t17161 t17162)
(.stop 127 t17163 t17162)))
(.right false 428750000000000000000000000
(.left false 187500000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17139 t17159)
(.stop 127 t17139 t17160))
(.left true 105000000000000000000000000
(.stop 191 t17165 t17166)
(.right true 163750000000000000000000000
(.stop 63 t17164 t17159)
(.stop 127 t17164 t17160))))
(.left false 187500000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17139 t17167)
(.stop 127 t17139 t17168))
(.left true 105000000000000000000000000
(.stop 159 t17165 t17162)
(.stop 191 t17164 t17162)))))
(.left false 375000000000000000000000000
(.right false 428750000000000000000000000
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.stop 127 t17172 t17166)
(.right true 163750000000000000000000000
(.stop 63 t17171 t17159)
(.stop 159 t17171 t17160)))
(.left false 312500000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17153 t17159)
(.stop 159 t17153 t17160))
(.right true 163750000000000000000000000
(.stop 95 t17154 t17159)
(.right true 193437500000000000000000000
(.stop 95 t17154 t17169)
(.stop 127 t17154 t17170)))))
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.stop 127 t17172 t17162)
(.right true 163750000000000000000000000
(.stop 95 t17171 t17167)
(.stop 159 t17171 t17168)))
(.left false 312500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17153 t17167)
(.stop 159 t17153 t17168))
(.right true 163750000000000000000000000
(.stop 95 t17154 t17167)
(.right true 193437500000000000000000000
(.stop 95 t17154 t17173)
(.stop 127 t17154 t17174))))))
(.right false 428750000000000000000000000
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.stop 127 t17158 t17166)
(.right true 163750000000000000000000000
(.stop 95 t17157 t17159)
(.stop 159 t17157 t17160)))
(.right true 163750000000000000000000000
(.stop 95 t17115 t17159)
(.right true 193437500000000000000000000
(.stop 95 t17115 t17169)
(.right false 385875000000000000000000000
(.stop 127 t17115 t17175)
(.stop 159 t17115 t17176)))))
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.stop 127 t17158 t17162)
(.right true 163750000000000000000000000
(.stop 95 t17157 t17167)
(.stop 159 t17157 t17168)))
(.right true 163750000000000000000000000
(.stop 95 t17115 t17167)
(.right true 193437500000000000000000000
(.stop 95 t17115 t17173)
(.left false 437500000000000000000000000
(.stop 159 t17177 t17174)
(.stop 159 t17178 t17174))))))))
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.right false 600250000000000000000000000
(.left false 62500000000000000000000000
(.stop 95 t17161 t17179)
(.stop 127 t17163 t17179))
(.stop 127 t17108 t17180))
(.left false 187500000000000000000000000
(.right false 600250000000000000000000000
(.left true 105000000000000000000000000
(.stop 127 t17182 t17179)
(.stop 127 t17181 t17179))
(.stop 159 t17139 t17180))
(.right false 600250000000000000000000000
(.left true 105000000000000000000000000
(.stop 127 t17165 t17179)
(.stop 159 t17164 t17179))
(.left true 105000000000000000000000000
(.stop 127 t17165 t17180)
(.stop 127 t17164 t17180)))))
(.left false 375000000000000000000000000
(.left true 105000000000000000000000000
(.right false 600250000000000000000000000
(.left true 61250000000000000000000000
(.stop 127 t17172 t17179)
(.left false 312500000000000000000000000
(.stop 127 t17185 t17179)
(.stop 127 t17186 t17179)))
(.left true 61250000000000000000000000
(.stop 127 t17172 t17180)
(.stop 159 t17171 t17180)))
(.left false 312500000000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17153 t17183)
(.stop 127 t17153 t17184))
(.stop 159 t17153 t17180))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17154 t17183)
(.stop 159 t17154 t17184))
(.stop 159 t17154 t17180))))
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.right false 600250000000000000000000000
(.stop 127 t17158 t17179)
(.stop 127 t17158 t17180))
(.right false 600250000000000000000000000
(.stop 191 t17157 t17179)
(.stop 159 t17157 t17180)))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17115 t17183)
(.left true 131250000000000000000000000
(.stop 255 t17189 t17184)
(.left false 437500000000000000000000000
(.stop 159 t17187 t17184)
(.stop 159 t17188 t17184))))
(.right true 163750000000000000000000000
(.stop 95 t17115 t17190)
(.left true 131250000000000000000000000
(.stop 159 t17189 t17192)
(.stop 159 t17191 t17192)))))))))
(.right false 343000000000000000000000000
(.right false 171500000000000000000000000
(.left false 750000000000000000000000000
(.right false 85750000000000000000000000
(.left false 625000000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17193 t17194)
(.stop 95 t17193 t17195))
(.right true 163750000000000000000000000
(.stop 63 t17196 t17194)
(.stop 95 t17196 t17195)))
(.left false 625000000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17193 t17143)
(.right false 128625000000000000000000000
(.stop 95 t17193 t17145)
(.stop 127 t17193 t17146)))
(.right true 163750000000000000000000000
(.stop 63 t17196 t17143)
(.right false 128625000000000000000000000
(.stop 95 t17196 t17145)
(.left true 105000000000000000000000000
(.stop 95 t17197 t17146)
(.stop 95 t17126 t17146))))))
(.right false 85750000000000000000000000
(.left false 875000000000000000000000000
(.left true 105000000000000000000000000
(.stop 95 t17199 t17131)
(.stop 95 t17198 t17131))
(.left true 105000000000000000000000000
(.stop 95 t17201 t17131)
(.stop 95 t17200 t17131)))
(.left true 105000000000000000000000000
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17199 t17143)
(.stop 95 t17199 t17144))
(.right true 163750000000000000000000000
(.stop 63 t17201 t17143)
(.stop 95 t17201 t17144)))
(.left false 875000000000000000000000000
(.right false 128625000000000000000000000
(.stop 95 t17198 t17202)
(.stop 191 t17198 t17203))
(.right false 128625000000000000000000000
(.stop 95 t17200 t17202)
(.stop 191 t17200 t17203))))))
(.left false 750000000000000000000000000
(.right false 257250000000000000000000000
(.left true 105000000000000000000000000
(.left false 625000000000000000000000000
(.right false 214375000000000000000000000
(.stop 127 t17204 t17152)
(.right true 163750000000000000000000000
(.stop 63 t17204 t17149)
(.stop 95 t17204 t17136)))
(.right false 214375000000000000000000000
(.stop 127 t17197 t17152)
(.right true 163750000000000000000000000
(.stop 63 t17197 t17149)
(.stop 95 t17197 t17136))))
(.right false 214375000000000000000000000
(.left false 625000000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17125 t17147)
(.stop 127 t17125 t17135))
(.right true 163750000000000000000000000
(.stop 63 t17126 t17147)
(.stop 127 t17126 t17135)))
(.left false 625000000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17125 t17149)
(.stop 127 t17125 t17136))
(.right true 163750000000000000000000000
(.stop 63 t17126 t17149)
(.stop 159 t17126 t17136)))))
(.left true 105000000000000000000000000
(.left false 625000000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17204 t17137)
(.left true 61250000000000000000000000
(.stop 95 t17208 t17138)
(.stop 159 t17207 t17138)))
(.right true 163750000000000000000000000
(.stop 95 t17197 t17137)
(.left true 61250000000000000000000000
(.stop 95 t17210 t17138)
(.stop 159 t17209 t17138))))
(.left false 625000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17125 t17137)
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17125 t17205)
(.stop 127 t17125 t17206))
(.right true 193437500000000000000000000
(.stop 95 t17125 t17155)
(.stop 127 t17125 t17156))))
(.right true 163750000000000000000000000
(.stop 95 t17126 t17137)
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17126 t17205)
(.stop 127 t17126 t17206))
(.right true 193437500000000000000000000
(.stop 95 t17126 t17155)
(.stop 127 t17126 t17156)))))))
(.right false 257250000000000000000000000
(.left true 105000000000000000000000000
(.right false 214375000000000000000000000
(.left false 875000000000000000000000000
(.stop 127 t17199 t17152)
(.stop 127 t17201 t17152))
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17199 t17149)
(.stop 127 t17199 t17136))
(.right true 163750000000000000000000000
(.stop 63 t17201 t17149)
(.stop 127 t17201 t17136))))
(.right false 214375000000000000000000000
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17198 t17147)
(.stop 127 t17198 t17135))
(.right true 163750000000000000000000000
(.stop 63 t17200 t17147)
(.stop 127 t17200 t17135)))
(.right true 163750000000000000000000000
(.stop 95 t17127 t17149)
(.left false 875000000000000000000000000
(.stop 159 t17198 t17136)
(.stop 127 t17200 t17136)))))
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17214 t17137)
(.stop 127 t17214 t17138))
(.right true 163750000000000000000000000
(.stop 95 t17211 t17137)
(.left false 875000000000000000000000000
(.stop 159 t17212 t17138)
(.stop 159 t17213 t17138))))
(.right true 163750000000000000000000000
(.stop 95 t17127 t17137)
(.left false 875000000000000000000000000
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17198 t17205)
(.stop 127 t17198 t17206))
(.right true 193437500000000000000000000
(.stop 95 t17198 t17155)
(.stop 127 t17198 t17156)))
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17200 t17205)
(.stop 127 t17200 t17206))
(.right true 193437500000000000000000000
(.stop 95 t17200 t17155)
(.stop 127 t17200 t17156)))))))))
(.right false 514500000000000000000000000
(.left false 750000000000000000000000000
(.right false 428750000000000000000000000
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.left false 625000000000000000000000000
(.stop 127 t17208 t17166)
(.stop 127 t17210 t17166))
(.left false 625000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17207 t17159)
(.stop 159 t17207 t17160))
(.right true 163750000000000000000000000
(.stop 95 t17209 t17159)
(.stop 159 t17209 t17160))))
(.left false 625000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17125 t17159)
(.right true 193437500000000000000000000
(.stop 95 t17125 t17169)
(.right false 385875000000000000000000000
(.stop 127 t17125 t17175)
(.stop 159 t17125 t17176))))
(.right true 163750000000000000000000000
(.stop 95 t17126 t17159)
(.right true 193437500000000000000000000
(.stop 95 t17126 t17169)
(.right false 385875000000000000000000000
(.stop 159 t17126 t17175)
(.stop 159 t17126 t17176))))))
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.left false 625000000000000000000000000
(.stop 127 t17208 t17162)
(.stop 127 t17210 t17162))
(.left false 625000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17207 t17167)
(.stop 159 t17207 t17168))
(.right true 163750000000000000000000000
(.stop 95 t17209 t17167)
(.stop 159 t17209 t17168))))
(.left false 625000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17125 t17167)
(.left true 131250000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17216 t17173)
(.stop 159 t17216 t17174))
(.right true 193437500000000000000000000
(.stop 95 t17215 t17173)
(.stop 191 t17215 t17174))))
(.right true 163750000000000000000000000
(.stop 95 t17126 t17167)
(.left true 131250000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17218 t17173)
(.stop 159 t17218 t17174))
(.right true 193437500000000000000000000
(.stop 95 t17217 t17173)
(.stop 191 t17217 t17174)))))))
(.right false 428750000000000000000000000
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17214 t17159)
(.stop 159 t17214 t17160))
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17212 t17159)
(.stop 159 t17212 t17160))
(.right true 163750000000000000000000000
(.stop 95 t17213 t17159)
(.stop 159 t17213 t17160))))
(.right true 163750000000000000000000000
(.stop 95 t17127 t17159)
(.left false 875000000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17198 t17169)
(.right false 385875000000000000000000000
(.stop 127 t17198 t17175)
(.stop 159 t17198 t17176)))
(.right true 193437500000000000000000000
(.stop 95 t17200 t17169)
(.right false 385875000000000000000000000
(.stop 127 t17200 t17175)
(.stop 159 t17200 t17176))))))
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.left false 875000000000000000000000000
(.stop 127 t17223 t17162)
(.stop 127 t17224 t17162))
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17212 t17167)
(.stop 159 t17212 t17168))
(.right true 163750000000000000000000000
(.stop 95 t17213 t17167)
(.stop 159 t17213 t17168))))
(.right true 163750000000000000000000000
(.stop 95 t17127 t17167)
(.left false 875000000000000000000000000
(.left true 131250000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17220 t17173)
(.stop 159 t17220 t17174))
(.right true 193437500000000000000000000
(.stop 95 t17219 t17173)
(.stop 191 t17219 t17174)))
(.left true 131250000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17222 t17173)
(.stop 159 t17222 t17174))
(.right true 193437500000000000000000000
(.stop 95 t17221 t17173)
(.stop 191 t17221 t17174))))))))
(.left false 750000000000000000000000000
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.right false 600250000000000000000000000
(.left false 625000000000000000000000000
(.stop 127 t17208 t17179)
(.stop 127 t17210 t17179))
(.left false 625000000000000000000000000
(.stop 127 t17208 t17180)
(.stop 127 t17210 t17180)))
(.left false 625000000000000000000000000
(.right false 600250000000000000000000000
(.stop 191 t17207 t17179)
(.stop 159 t17207 t17180))
(.right false 600250000000000000000000000
(.stop 159 t17209 t17179)
(.stop 159 t17209 t17180))))
(.left false 625000000000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17125 t17183)
(.left true 131250000000000000000000000
(.stop 191 t17216 t17184)
(.right true 193437500000000000000000000
(.stop 95 t17215 t17225)
(.stop 159 t17215 t17226))))
(.left true 131250000000000000000000000
(.stop 191 t17216 t17180)
(.right true 163750000000000000000000000
(.stop 95 t17215 t17190)
(.stop 159 t17215 t17192))))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17126 t17183)
(.left true 131250000000000000000000000
(.stop 191 t17218 t17184)
(.right true 193437500000000000000000000
(.stop 95 t17217 t17225)
(.stop 159 t17217 t17226))))
(.left true 131250000000000000000000000
(.stop 191 t17218 t17180)
(.right true 163750000000000000000000000
(.stop 95 t17217 t17190)
(.stop 159 t17217 t17192))))))
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.right false 600250000000000000000000000
(.left false 875000000000000000000000000
(.stop 127 t17223 t17179)
(.stop 127 t17224 t17179))
(.left false 875000000000000000000000000
(.stop 127 t17223 t17180)
(.stop 127 t17224 t17180)))
(.right false 600250000000000000000000000
(.left false 875000000000000000000000000
(.stop 159 t17212 t17179)
(.stop 159 t17213 t17179))
(.left false 875000000000000000000000000
(.stop 159 t17212 t17180)
(.stop 159 t17213 t17180))))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17127 t17183)
(.left true 131250000000000000000000000
(.left false 875000000000000000000000000
(.stop 191 t17220 t17184)
(.stop 191 t17222 t17184))
(.left false 875000000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17219 t17225)
(.stop 159 t17219 t17226))
(.right true 193437500000000000000000000
(.stop 95 t17221 t17225)
(.stop 159 t17221 t17226)))))
(.left true 131250000000000000000000000
(.left false 875000000000000000000000000
(.stop 191 t17220 t17180)
(.stop 191 t17222 t17180))
(.right true 163750000000000000000000000
(.stop 95 t17227 t17190)
(.left false 875000000000000000000000000
(.stop 159 t17219 t17192)
(.stop 159 t17221 t17192))))))))))

theorem tree10_ok : Route.test 92 359 61472008613607 tree10 x1 y0 = true := by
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
(.stop 63 t17228 t17100)
(.stop 63 t17229 t17100))
(.left true 215937500000000000000000000
(.stop 63 t17228 t17101)
(.stop 127 t17229 t17101)))
(.right false 171500000000000000000000000
(.left true 215937500000000000000000000
(.stop 63 t17230 t17100)
(.stop 95 t17231 t17100))
(.left true 215937500000000000000000000
(.stop 95 t17230 t17101)
(.left true 310859375000000000000000000
(.stop 95 t17232 t17101)
(.stop 95 t17233 t17101)))))
(.left false 125000000000000000000000000
(.right false 514500000000000000000000000
(.left true 215937500000000000000000000
(.stop 95 t17228 t17107)
(.left true 310859375000000000000000000
(.stop 63 t17234 t17107)
(.stop 63 t17235 t17107)))
(.left true 215937500000000000000000000
(.stop 95 t17228 t17109)
(.left true 310859375000000000000000000
(.stop 95 t17234 t17109)
(.stop 63 t17235 t17109))))
(.right false 514500000000000000000000000
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.stop 63 t17230 t17112)
(.stop 95 t17230 t17111))
(.left true 310859375000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t17236 t17107)
(.stop 95 t17237 t17107))
(.left false 187500000000000000000000000
(.stop 63 t17238 t17107)
(.stop 95 t17239 t17107))))
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t17230 t17114)
(.stop 95 t17230 t17113))
(.left true 310859375000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t17236 t17109)
(.stop 95 t17237 t17109))
(.left false 187500000000000000000000000
(.stop 95 t17238 t17109)
(.stop 95 t17239 t17109)))))))
(.left true 823437500000000000000000000
(.right false 343000000000000000000000000
(.left false 125000000000000000000000000
(.left true 614609375000000000000000000
(.stop 63 t17240 t17241)
(.stop 47 t17242 t17241))
(.left true 614609375000000000000000000
(.right false 171500000000000000000000000
(.stop 47 t17243 t17100)
(.stop 63 t17243 t17101))
(.stop 63 t17244 t17241)))
(.left false 125000000000000000000000000
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.stop 63 t17240 t17107)
(.stop 47 t17242 t17107))
(.left true 614609375000000000000000000
(.stop 63 t17240 t17109)
(.stop 47 t17242 t17109)))
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.stop 95 t17243 t17107)
(.stop 63 t17244 t17107))
(.left true 614609375000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t17245 t17109)
(.stop 63 t17246 t17109))
(.left false 187500000000000000000000000
(.stop 47 t17247 t17109)
(.stop 63 t17248 t17109))))))
(.right false 343000000000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t17249 t17241)
(.left true 1070234375000000000000000000
(.stop 47 t17250 t17241)
(.stop 31 t17251 t17241)))
(.left false 125000000000000000000000000
(.left true 1070234375000000000000000000
(.stop 47 t17252 t17253)
(.stop 31 t17254 t17253))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.stop 47 t17250 t17107)
(.stop 47 t17250 t17109))
(.stop 47 t17251 t17253))))))
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.left false 375000000000000000000000000
(.right false 171500000000000000000000000
(.left true 215937500000000000000000000
(.stop 63 t17255 t17100)
(.left true 310859375000000000000000000
(.stop 63 t17256 t17100)
(.stop 63 t17257 t17100)))
(.left true 215937500000000000000000000
(.right false 257250000000000000000000000
(.stop 63 t17255 t17105)
(.stop 95 t17255 t17106))
(.left true 310859375000000000000000000
(.right false 257250000000000000000000000
(.stop 95 t17256 t17105)
(.stop 95 t17256 t17106))
(.left false 312500000000000000000000000
(.stop 95 t17258 t17101)
(.right false 257250000000000000000000000
(.stop 63 t17259 t17105)
(.stop 95 t17259 t17106))))))
(.right false 171500000000000000000000000
(.left true 215937500000000000000000000
(.stop 63 t17260 t17100)
(.left true 310859375000000000000000000
(.stop 95 t17261 t17100)
(.left false 437500000000000000000000000
(.stop 63 t17262 t17100)
(.stop 95 t17263 t17100))))
(.left true 215937500000000000000000000
(.right false 257250000000000000000000000
(.stop 95 t17260 t17105)
(.stop 95 t17260 t17106))
(.right false 257250000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t17261 t17105)
(.left false 437500000000000000000000000
(.stop 95 t17262 t17105)
(.stop 95 t17263 t17105)))
(.left true 310859375000000000000000000
(.stop 95 t17261 t17106)
(.left false 437500000000000000000000000
(.stop 95 t17262 t17106)
(.right true 105000000000000000000000000
(.stop 95 t17263 t17122)
(.stop 95 t17263 t17121))))))))
(.left false 375000000000000000000000000
(.right false 514500000000000000000000000
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t17255 t17112)
(.left false 312500000000000000000000000
(.stop 95 t17264 t17111)
(.stop 95 t17265 t17111)))
(.left true 310859375000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t17256 t17112)
(.left false 312500000000000000000000000
(.stop 95 t17266 t17111)
(.stop 95 t17267 t17111)))
(.left false 312500000000000000000000000
(.right true 105000000000000000000000000
(.stop 63 t17258 t17112)
(.stop 95 t17258 t17111))
(.right true 105000000000000000000000000
(.stop 95 t17259 t17112)
(.stop 127 t17259 t17111)))))
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t17255 t17114)
(.left false 312500000000000000000000000
(.stop 95 t17264 t17113)
(.stop 95 t17265 t17113)))
(.left true 310859375000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t17256 t17114)
(.left false 312500000000000000000000000
(.stop 95 t17266 t17113)
(.stop 95 t17267 t17113)))
(.left false 312500000000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t17258 t17114)
(.stop 95 t17258 t17113))
(.right true 105000000000000000000000000
(.stop 95 t17259 t17114)
(.stop 159 t17259 t17113))))))
(.right false 514500000000000000000000000
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t17260 t17112)
(.stop 127 t17260 t17111))
(.left true 310859375000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t17261 t17112)
(.right false 428750000000000000000000000
(.stop 95 t17261 t17123)
(.stop 95 t17261 t17124)))
(.right true 105000000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t17262 t17112)
(.right true 61250000000000000000000000
(.stop 95 t17263 t17269)
(.stop 95 t17263 t17268)))
(.left false 437500000000000000000000000
(.right false 428750000000000000000000000
(.stop 95 t17262 t17123)
(.stop 95 t17262 t17124))
(.right false 428750000000000000000000000
(.stop 127 t17263 t17123)
(.stop 127 t17263 t17124))))))
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t17260 t17114)
(.stop 95 t17260 t17113))
(.left true 310859375000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t17261 t17114)
(.left false 437500000000000000000000000
(.stop 95 t17270 t17113)
(.stop 127 t17271 t17113)))
(.right true 105000000000000000000000000
(.left false 437500000000000000000000000
(.stop 127 t17262 t17114)
(.right true 61250000000000000000000000
(.stop 95 t17263 t17277)
(.stop 95 t17263 t17276)))
(.left false 437500000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t17272 t17113)
(.stop 95 t17273 t17113))
(.left true 372558593750000000000000000
(.stop 95 t17274 t17113)
(.stop 127 t17275 t17113)))))))))
(.left true 823437500000000000000000000
(.right false 343000000000000000000000000
(.left false 375000000000000000000000000
(.left true 614609375000000000000000000
(.right false 171500000000000000000000000
(.stop 63 t17278 t17100)
(.left false 312500000000000000000000000
(.stop 63 t17279 t17101)
(.stop 63 t17280 t17101)))
(.right false 171500000000000000000000000
(.stop 47 t17281 t17100)
(.left false 312500000000000000000000000
(.stop 47 t17282 t17101)
(.stop 63 t17283 t17101))))
(.left true 614609375000000000000000000
(.right false 171500000000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t17284 t17100)
(.stop 95 t17285 t17100))
(.left false 437500000000000000000000000
(.right false 257250000000000000000000000
(.stop 63 t17284 t17105)
(.stop 95 t17284 t17106))
(.right false 257250000000000000000000000
(.stop 95 t17285 t17105)
(.left true 524433593750000000000000000
(.stop 95 t17286 t17106)
(.stop 95 t17287 t17106)))))
(.right false 171500000000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t17288 t17100)
(.stop 63 t17289 t17100))
(.left false 437500000000000000000000000
(.stop 95 t17288 t17101)
(.left true 714277343750000000000000000
(.stop 95 t17290 t17101)
(.stop 63 t17291 t17101))))))
(.left false 375000000000000000000000000
(.left true 614609375000000000000000000
(.right false 514500000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t17279 t17107)
(.left true 524433593750000000000000000
(.stop 95 t17292 t17107)
(.stop 95 t17293 t17107)))
(.left false 312500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t17294 t17109)
(.stop 63 t17295 t17109))
(.left true 524433593750000000000000000
(.right true 105000000000000000000000000
(.stop 63 t17292 t17114)
(.stop 95 t17292 t17113))
(.stop 95 t17293 t17109))))
(.right false 514500000000000000000000000
(.left false 312500000000000000000000000
(.stop 63 t17282 t17107)
(.stop 95 t17283 t17107))
(.left false 312500000000000000000000000
(.stop 63 t17282 t17109)
(.left true 714277343750000000000000000
(.stop 95 t17296 t17109)
(.stop 63 t17297 t17109)))))
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.left false 437500000000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t17284 t17112)
(.left true 524433593750000000000000000
(.stop 95 t17298 t17111)
(.stop 95 t17299 t17111)))
(.right true 105000000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t17286 t17112)
(.stop 95 t17287 t17112))
(.left true 524433593750000000000000000
(.right false 428750000000000000000000000
(.stop 95 t17286 t17123)
(.stop 95 t17286 t17124))
(.right false 428750000000000000000000000
(.stop 95 t17287 t17123)
(.stop 95 t17287 t17124)))))
(.left false 437500000000000000000000000
(.left true 714277343750000000000000000
(.stop 95 t17300 t17107)
(.stop 63 t17301 t17107))
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t17290 t17112)
(.stop 159 t17290 t17111))
(.stop 95 t17291 t17107))))
(.left true 614609375000000000000000000
(.left false 437500000000000000000000000
(.right true 105000000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t17298 t17114)
(.stop 95 t17299 t17114))
(.left true 524433593750000000000000000
(.stop 127 t17298 t17113)
(.stop 127 t17299 t17113)))
(.right true 105000000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t17286 t17114)
(.stop 95 t17287 t17114))
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.stop 127 t17286 t17302)
(.stop 127 t17286 t17303))
(.right false 600250000000000000000000000
(.stop 127 t17287 t17302)
(.stop 159 t17287 t17303)))))
(.left false 437500000000000000000000000
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.stop 63 t17300 t17114)
(.stop 95 t17300 t17113))
(.stop 63 t17301 t17109))
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t17290 t17114)
(.right false 600250000000000000000000000
(.stop 95 t17290 t17302)
(.stop 127 t17290 t17303)))
(.right true 105000000000000000000000000
(.stop 63 t17291 t17114)
(.stop 95 t17291 t17113))))))))
(.left false 375000000000000000000000000
(.right false 343000000000000000000000000
(.left true 1070234375000000000000000000
(.stop 47 t17304 t17241)
(.stop 31 t17305 t17241))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.stop 47 t17304 t17107)
(.stop 63 t17304 t17109))
(.stop 47 t17305 t17253)))
(.right false 343000000000000000000000000
(.left true 1070234375000000000000000000
(.left false 437500000000000000000000000
(.stop 47 t17306 t17241)
(.stop 63 t17307 t17241))
(.stop 47 t17308 t17241))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.left false 437500000000000000000000000
(.stop 47 t17306 t17107)
(.stop 63 t17307 t17107))
(.left false 437500000000000000000000000
(.stop 63 t17306 t17109)
(.left true 942089843750000000000000000
(.stop 63 t17309 t17109)
(.stop 47 t17310 t17109))))
(.stop 47 t17308 t17253)))))))
(.left true 2873750000000000000000000000
(.left false 250000000000000000000000000
(.left true 2038437500000000000000000000
(.right false 343000000000000000000000000
(.stop 47 t17311 t17241)
(.left false 125000000000000000000000000
(.stop 31 t17312 t17253)
(.stop 31 t17313 t17253)))
(.stop 23 t17314 t17315))
(.left true 2038437500000000000000000000
(.left false 375000000000000000000000000
(.right false 343000000000000000000000000
(.stop 31 t17316 t17241)
(.stop 31 t17316 t17253))
(.right false 343000000000000000000000000
(.stop 31 t17317 t17241)
(.stop 47 t17317 t17253)))
(.left false 375000000000000000000000000
(.stop 23 t17318 t17315)
(.stop 23 t17319 t17315))))
(.left false 250000000000000000000000000
(.left true 3860937500000000000000000000
(.stop 23 t17320 t17315)
(.stop 15 t17321 t17315))
(.left true 3860937500000000000000000000
(.stop 23 t17322 t17315)
(.stop 15 t17323 t17315)))))
(.left true 1355000000000000000000000000
(.left false 750000000000000000000000000
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.right false 171500000000000000000000000
(.left false 625000000000000000000000000
(.left true 215937500000000000000000000
(.stop 95 t17324 t17100)
(.left true 310859375000000000000000000
(.stop 95 t17325 t17100)
(.right false 85750000000000000000000000
(.stop 95 t17326 t17327)
(.left false 562500000000000000000000000
(.stop 95 t17328 t17329)
(.stop 95 t17330 t17329)))))
(.left true 215937500000000000000000000
(.stop 95 t17331 t17100)
(.right false 85750000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t17332 t17327)
(.stop 95 t17333 t17327))
(.left true 310859375000000000000000000
(.stop 95 t17332 t17329)
(.left false 687500000000000000000000000
(.stop 95 t17334 t17329)
(.stop 95 t17335 t17329))))))
(.left false 625000000000000000000000000
(.left true 215937500000000000000000000
(.right false 257250000000000000000000000
(.stop 95 t17324 t17105)
(.stop 95 t17324 t17106))
(.right false 257250000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t17325 t17105)
(.right true 105000000000000000000000000
(.stop 127 t17326 t17337)
(.left false 562500000000000000000000000
(.stop 95 t17328 t17336)
(.stop 95 t17330 t17336))))
(.left true 310859375000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t17325 t17122)
(.stop 95 t17325 t17121))
(.right true 105000000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t17328 t17122)
(.stop 95 t17330 t17122))
(.left false 562500000000000000000000000
(.stop 95 t17328 t17121)
(.stop 127 t17330 t17121))))))
(.right false 257250000000000000000000000
(.left true 215937500000000000000000000
(.stop 95 t17331 t17105)
(.left true 310859375000000000000000000
(.stop 95 t17332 t17105)
(.right true 105000000000000000000000000
(.stop 191 t17333 t17337)
(.left false 687500000000000000000000000
(.stop 95 t17334 t17336)
(.stop 127 t17335 t17336)))))
(.left true 215937500000000000000000000
(.stop 95 t17331 t17106)
(.right true 105000000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t17332 t17122)
(.left false 687500000000000000000000000
(.stop 95 t17334 t17122)
(.stop 127 t17335 t17122)))
(.left true 310859375000000000000000000
(.stop 95 t17332 t17121)
(.left false 687500000000000000000000000
(.stop 127 t17334 t17121)
(.stop 127 t17335 t17121))))))))
(.right false 514500000000000000000000000
(.left false 625000000000000000000000000
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t17324 t17112)
(.stop 127 t17324 t17111))
(.right true 105000000000000000000000000
(.left true 310859375000000000000000000
(.stop 127 t17325 t17112)
(.right true 61250000000000000000000000
(.stop 127 t17326 t17269)
(.left false 562500000000000000000000000
(.stop 127 t17328 t17268)
(.stop 127 t17330 t17268))))
(.left true 310859375000000000000000000
(.right false 428750000000000000000000000
(.stop 95 t17325 t17123)
(.stop 127 t17325 t17124))
(.right false 428750000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t17328 t17123)
(.stop 127 t17330 t17123))
(.left false 562500000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t17338 t17124)
(.stop 95 t17339 t17124))
(.left true 372558593750000000000000000
(.stop 95 t17340 t17124)
(.stop 95 t17341 t17124)))))))
(.right true 105000000000000000000000000
(.left true 215937500000000000000000000
(.stop 95 t17331 t17112)
(.left true 310859375000000000000000000
(.stop 127 t17332 t17112)
(.right true 61250000000000000000000000
(.stop 127 t17333 t17269)
(.right false 428750000000000000000000000
(.stop 127 t17333 t17346)
(.stop 127 t17333 t17347)))))
(.left true 215937500000000000000000000
(.stop 127 t17331 t17111)
(.left true 310859375000000000000000000
(.right false 428750000000000000000000000
(.stop 95 t17332 t17123)
(.stop 127 t17332 t17124))
(.right false 428750000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t17342 t17123)
(.stop 159 t17343 t17123))
(.left true 372558593750000000000000000
(.stop 127 t17342 t17124)
(.left false 687500000000000000000000000
(.stop 127 t17344 t17124)
(.stop 127 t17345 t17124))))))))
(.left false 625000000000000000000000000
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t17324 t17114)
(.stop 127 t17324 t17113))
(.right true 105000000000000000000000000
(.left true 310859375000000000000000000
(.stop 127 t17325 t17114)
(.right true 61250000000000000000000000
(.stop 127 t17326 t17277)
(.left false 562500000000000000000000000
(.stop 127 t17328 t17276)
(.stop 127 t17330 t17276))))
(.left true 310859375000000000000000000
(.right true 131250000000000000000000000
(.stop 127 t17325 t17130)
(.stop 159 t17325 t17129))
(.left false 562500000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t17338 t17113)
(.stop 159 t17339 t17113))
(.left true 372558593750000000000000000
(.stop 127 t17340 t17113)
(.right false 600250000000000000000000000
(.stop 127 t17341 t17302)
(.stop 127 t17341 t17303)))))))
(.right true 105000000000000000000000000
(.left true 215937500000000000000000000
(.stop 95 t17331 t17114)
(.left true 310859375000000000000000000
(.stop 127 t17332 t17114)
(.right true 61250000000000000000000000
(.stop 127 t17333 t17277)
(.left false 687500000000000000000000000
(.stop 127 t17334 t17276)
(.stop 127 t17335 t17276)))))
(.left true 215937500000000000000000000
(.stop 127 t17331 t17113)
(.left true 310859375000000000000000000
(.right true 131250000000000000000000000
(.stop 127 t17332 t17130)
(.stop 127 t17332 t17129))
(.left true 372558593750000000000000000
(.right true 131250000000000000000000000
(.stop 127 t17342 t17130)
(.stop 159 t17342 t17129))
(.right true 131250000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t17344 t17130)
(.stop 127 t17345 t17130))
(.left false 687500000000000000000000000
(.stop 159 t17344 t17129)
(.stop 159 t17345 t17129))))))))))
(.left true 823437500000000000000000000
(.right false 343000000000000000000000000
(.left false 625000000000000000000000000
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.left false 562500000000000000000000000
(.right false 85750000000000000000000000
(.stop 95 t17348 t17327)
(.stop 95 t17348 t17329))
(.right false 85750000000000000000000000
(.stop 95 t17349 t17327)
(.left true 524433593750000000000000000
(.stop 95 t17350 t17329)
(.stop 95 t17351 t17329))))
(.left false 562500000000000000000000000
(.stop 127 t17352 t17100)
(.left true 714277343750000000000000000
(.stop 95 t17353 t17100)
(.stop 63 t17354 t17100))))
(.left true 614609375000000000000000000
(.right false 257250000000000000000000000
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t17355 t17105)
(.stop 95 t17356 t17105))
(.left true 524433593750000000000000000
(.stop 127 t17350 t17105)
(.right true 105000000000000000000000000
(.stop 95 t17351 t17337)
(.stop 95 t17351 t17336))))
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.stop 191 t17355 t17106)
(.stop 159 t17356 t17106))
(.right true 105000000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t17350 t17122)
(.stop 95 t17351 t17122))
(.left true 524433593750000000000000000
(.stop 95 t17350 t17121)
(.stop 127 t17351 t17121)))))
(.left false 562500000000000000000000000
(.left true 714277343750000000000000000
(.right false 257250000000000000000000000
(.stop 63 t17357 t17105)
(.stop 95 t17357 t17106))
(.stop 95 t17358 t17101))
(.right false 257250000000000000000000000
(.left true 714277343750000000000000000
(.stop 95 t17353 t17105)
(.stop 95 t17354 t17105))
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t17353 t17122)
(.stop 95 t17353 t17121))
(.stop 95 t17354 t17106))))))
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.right false 85750000000000000000000000
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t17359 t17327)
(.stop 95 t17360 t17327))
(.left true 524433593750000000000000000
(.stop 95 t17361 t17327)
(.stop 95 t17362 t17327)))
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t17359 t17329)
(.stop 127 t17360 t17329))
(.left true 524433593750000000000000000
(.stop 95 t17361 t17329)
(.right true 105000000000000000000000000
(.stop 127 t17362 t17364)
(.stop 159 t17362 t17363)))))
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right false 85750000000000000000000000
(.stop 95 t17365 t17327)
(.stop 95 t17365 t17329))
(.right false 85750000000000000000000000
(.stop 63 t17366 t17327)
(.stop 95 t17366 t17329)))
(.left true 714277343750000000000000000
(.right false 85750000000000000000000000
(.stop 95 t17367 t17327)
(.right false 128625000000000000000000000
(.stop 95 t17367 t17368)
(.stop 159 t17367 t17369)))
(.right false 85750000000000000000000000
(.stop 95 t17370 t17327)
(.left true 767670898437500000000000000
(.stop 95 t17371 t17329)
(.stop 95 t17372 t17329))))))
(.left true 614609375000000000000000000
(.right false 257250000000000000000000000
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t17359 t17337)
(.stop 95 t17359 t17336))
(.right true 105000000000000000000000000
(.stop 127 t17360 t17337)
(.stop 159 t17360 t17336)))
(.right true 105000000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t17361 t17337)
(.right true 61250000000000000000000000
(.stop 95 t17362 t17376)
(.stop 127 t17362 t17375)))
(.left true 524433593750000000000000000
(.stop 127 t17361 t17336)
(.right false 214375000000000000000000000
(.stop 127 t17362 t17373)
(.stop 127 t17362 t17374)))))
(.right true 105000000000000000000000000
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t17359 t17122)
(.right true 61250000000000000000000000
(.stop 95 t17360 t17384)
(.stop 127 t17360 t17383)))
(.left true 524433593750000000000000000
(.stop 127 t17361 t17122)
(.right true 61250000000000000000000000
(.stop 95 t17362 t17384)
(.stop 127 t17362 t17383))))
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t17359 t17121)
(.left true 568334960937500000000000000
(.stop 127 t17377 t17121)
(.stop 127 t17378 t17121)))
(.left true 524433593750000000000000000
(.stop 127 t17361 t17121)
(.right false 300125000000000000000000000
(.stop 159 t17362 t17379)
(.left true 568334960937500000000000000
(.stop 127 t17380 t17381)
(.stop 127 t17382 t17381)))))))
(.right false 257250000000000000000000000
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t17365 t17337)
(.stop 127 t17365 t17336))
(.right true 105000000000000000000000000
(.stop 95 t17366 t17337)
(.stop 95 t17366 t17336)))
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t17385 t17337)
(.stop 127 t17386 t17337))
(.right false 214375000000000000000000000
(.stop 127 t17367 t17373)
(.stop 159 t17367 t17374)))
(.right true 105000000000000000000000000
(.left true 767670898437500000000000000
(.stop 95 t17371 t17337)
(.stop 95 t17372 t17337))
(.left true 767670898437500000000000000
(.stop 127 t17371 t17336)
(.stop 95 t17372 t17336)))))
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.stop 127 t17365 t17122)
(.left true 663256835937500000000000000
(.stop 127 t17387 t17121)
(.stop 127 t17388 t17121)))
(.right true 105000000000000000000000000
(.stop 95 t17366 t17122)
(.stop 159 t17366 t17121)))
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t17367 t17384)
(.left true 663256835937500000000000000
(.stop 127 t17385 t17383)
(.stop 127 t17386 t17383)))
(.left true 663256835937500000000000000
(.right false 300125000000000000000000000
(.stop 127 t17385 t17379)
(.stop 159 t17385 t17381))
(.left false 718750000000000000000000000
(.stop 127 t17389 t17121)
(.stop 159 t17390 t17121))))
(.right true 105000000000000000000000000
(.left true 767670898437500000000000000
(.stop 255 t17371 t17122)
(.stop 95 t17372 t17122))
(.left true 767670898437500000000000000
(.left false 718750000000000000000000000
(.stop 95 t17391 t17121)
(.stop 127 t17392 t17121))
(.stop 127 t17372 t17121)))))))))
(.left false 625000000000000000000000000
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.right true 105000000000000000000000000
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.right true 61250000000000000000000000
(.stop 95 t17355 t17269)
(.stop 95 t17355 t17268))
(.right false 428750000000000000000000000
(.stop 95 t17356 t17395)
(.stop 95 t17356 t17396)))
(.left true 524433593750000000000000000
(.right true 61250000000000000000000000
(.stop 95 t17350 t17269)
(.stop 127 t17350 t17268))
(.right true 61250000000000000000000000
(.stop 95 t17351 t17269)
(.right false 428750000000000000000000000
(.stop 95 t17351 t17346)
(.stop 127 t17351 t17347)))))
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.right false 428750000000000000000000000
(.stop 95 t17355 t17123)
(.stop 127 t17355 t17124))
(.right false 428750000000000000000000000
(.stop 127 t17356 t17123)
(.stop 159 t17356 t17124)))
(.right false 428750000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t17350 t17123)
(.left true 568334960937500000000000000
(.stop 127 t17393 t17123)
(.stop 127 t17394 t17123)))
(.left true 524433593750000000000000000
(.stop 159 t17350 t17124)
(.left true 568334960937500000000000000
(.stop 127 t17393 t17124)
(.stop 159 t17394 t17124))))))
(.left false 562500000000000000000000000
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.stop 127 t17357 t17112)
(.right false 428750000000000000000000000
(.stop 95 t17357 t17123)
(.stop 127 t17357 t17124)))
(.right true 105000000000000000000000000
(.stop 95 t17358 t17112)
(.right false 428750000000000000000000000
(.stop 95 t17358 t17123)
(.stop 95 t17358 t17124))))
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.right false 428750000000000000000000000
(.stop 95 t17353 t17395)
(.stop 127 t17353 t17396))
(.right false 428750000000000000000000000
(.stop 159 t17353 t17123)
(.left true 663256835937500000000000000
(.stop 159 t17397 t17124)
(.stop 159 t17398 t17124))))
(.right true 105000000000000000000000000
(.right false 428750000000000000000000000
(.stop 95 t17354 t17395)
(.stop 95 t17354 t17396))
(.right false 428750000000000000000000000
(.stop 95 t17354 t17123)
(.stop 159 t17354 t17124))))))
(.left true 614609375000000000000000000
(.right true 105000000000000000000000000
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.right true 61250000000000000000000000
(.stop 95 t17355 t17277)
(.stop 95 t17355 t17276))
(.right true 61250000000000000000000000
(.stop 95 t17356 t17277)
(.stop 127 t17356 t17276)))
(.left true 524433593750000000000000000
(.right true 61250000000000000000000000
(.stop 95 t17350 t17277)
(.stop 127 t17350 t17276))
(.right true 61250000000000000000000000
(.stop 95 t17351 t17277)
(.right false 600250000000000000000000000
(.stop 127 t17351 t17407)
(.stop 127 t17351 t17408)))))
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.stop 159 t17355 t17302)
(.stop 159 t17355 t17303))
(.right false 600250000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t17399 t17302)
(.stop 127 t17400 t17302))
(.left true 568334960937500000000000000
(.stop 159 t17399 t17303)
(.stop 159 t17400 t17303))))
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.right true 131250000000000000000000000
(.stop 127 t17350 t17402)
(.stop 159 t17350 t17401))
(.right true 131250000000000000000000000
(.stop 127 t17350 t17404)
(.stop 159 t17350 t17403)))
(.right false 600250000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t17393 t17302)
(.left false 593750000000000000000000000
(.stop 127 t17405 t17302)
(.stop 159 t17406 t17302)))
(.left true 568334960937500000000000000
(.stop 255 t17393 t17303)
(.right true 131250000000000000000000000
(.stop 159 t17394 t17404)
(.stop 255 t17394 t17403)))))))
(.left false 562500000000000000000000000
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 63 t17357 t17277)
(.stop 95 t17357 t17276))
(.right false 600250000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t17409 t17302)
(.stop 95 t17410 t17302))
(.left true 663256835937500000000000000
(.stop 159 t17409 t17303)
(.stop 127 t17410 t17303))))
(.right true 105000000000000000000000000
(.stop 95 t17358 t17114)
(.right false 600250000000000000000000000
(.stop 95 t17358 t17302)
(.stop 127 t17358 t17303))))
(.right true 105000000000000000000000000
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.stop 95 t17353 t17277)
(.right false 600250000000000000000000000
(.stop 95 t17353 t17407)
(.stop 127 t17353 t17408)))
(.right true 61250000000000000000000000
(.stop 95 t17354 t17277)
(.stop 127 t17354 t17276)))
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.left true 663256835937500000000000000
(.left false 593750000000000000000000000
(.stop 127 t17411 t17302)
(.stop 159 t17412 t17302))
(.left false 593750000000000000000000000
(.stop 127 t17413 t17302)
(.stop 127 t17414 t17302)))
(.left true 663256835937500000000000000
(.left false 593750000000000000000000000
(.stop 159 t17411 t17303)
(.right true 131250000000000000000000000
(.stop 127 t17412 t17404)
(.stop 159 t17412 t17403)))
(.left false 593750000000000000000000000
(.stop 127 t17413 t17303)
(.stop 159 t17414 t17303))))
(.right false 600250000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t17415 t17302)
(.stop 95 t17416 t17302))
(.left true 767670898437500000000000000
(.left false 593750000000000000000000000
(.stop 95 t17417 t17303)
(.stop 127 t17418 t17303))
(.stop 127 t17416 t17303))))))))
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.right true 105000000000000000000000000
(.left false 687500000000000000000000000
(.right true 61250000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t17359 t17269)
(.stop 127 t17360 t17269))
(.left true 524433593750000000000000000
(.stop 159 t17359 t17268)
(.right false 428750000000000000000000000
(.stop 127 t17360 t17346)
(.stop 127 t17360 t17347))))
(.right true 61250000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t17361 t17269)
(.right false 428750000000000000000000000
(.stop 127 t17362 t17423)
(.stop 127 t17362 t17424)))
(.left true 524433593750000000000000000
(.right false 428750000000000000000000000
(.stop 95 t17361 t17346)
(.stop 127 t17361 t17347))
(.right false 428750000000000000000000000
(.stop 159 t17362 t17346)
(.stop 159 t17362 t17347)))))
(.right false 428750000000000000000000000
(.left true 524433593750000000000000000
(.left false 687500000000000000000000000
(.stop 127 t17359 t17123)
(.stop 159 t17361 t17123))
(.left false 687500000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t17377 t17123)
(.stop 191 t17378 t17123))
(.right true 131250000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t17380 t17420)
(.stop 159 t17382 t17420))
(.left true 568334960937500000000000000
(.stop 127 t17380 t17419)
(.stop 191 t17382 t17419)))))
(.left true 524433593750000000000000000
(.left false 687500000000000000000000000
(.stop 191 t17359 t17124)
(.right true 131250000000000000000000000
(.stop 127 t17361 t17422)
(.stop 159 t17361 t17421)))
(.left false 687500000000000000000000000
(.right true 131250000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t17377 t17422)
(.stop 159 t17378 t17422))
(.left true 568334960937500000000000000
(.stop 159 t17377 t17421)
(.stop 191 t17378 t17421)))
(.right true 131250000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t17380 t17422)
(.stop 191 t17382 t17422))
(.left true 568334960937500000000000000
(.stop 159 t17380 t17421)
(.stop 255 t17382 t17421)))))))
(.right true 105000000000000000000000000
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.stop 95 t17365 t17269)
(.right false 428750000000000000000000000
(.stop 127 t17365 t17346)
(.stop 127 t17365 t17347)))
(.right false 428750000000000000000000000
(.stop 159 t17366 t17395)
(.right true 61250000000000000000000000
(.stop 95 t17366 t17424)
(.stop 127 t17366 t17347))))
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.right false 428750000000000000000000000
(.stop 127 t17367 t17423)
(.stop 127 t17367 t17424))
(.right false 428750000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t17385 t17346)
(.stop 127 t17386 t17346))
(.left true 663256835937500000000000000
(.stop 159 t17385 t17347)
(.stop 127 t17386 t17347))))
(.right true 61250000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t17371 t17269)
(.stop 95 t17372 t17269))
(.right false 428750000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t17371 t17346)
(.stop 95 t17372 t17346))
(.left true 767670898437500000000000000
(.stop 127 t17371 t17347)
(.stop 95 t17372 t17347))))))
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right false 428750000000000000000000000
(.left true 663256835937500000000000000
(.left false 656250000000000000000000000
(.stop 127 t17425 t17123)
(.stop 159 t17426 t17123))
(.stop 255 t17388 t17123))
(.left true 663256835937500000000000000
(.left false 656250000000000000000000000
(.stop 159 t17425 t17124)
(.stop 191 t17426 t17124))
(.left false 656250000000000000000000000
(.stop 127 t17427 t17124)
(.stop 159 t17428 t17124))))
(.right false 428750000000000000000000000
(.left true 767670898437500000000000000
(.stop 159 t17429 t17123)
(.stop 95 t17430 t17123))
(.left true 767670898437500000000000000
(.left false 656250000000000000000000000
(.stop 127 t17431 t17124)
(.stop 127 t17432 t17124))
(.stop 127 t17430 t17124))))
(.left true 714277343750000000000000000
(.right false 428750000000000000000000000
(.left true 663256835937500000000000000
(.left false 718750000000000000000000000
(.stop 191 t17433 t17123)
(.right true 131250000000000000000000000
(.stop 159 t17434 t17420)
(.stop 159 t17434 t17419)))
(.left false 718750000000000000000000000
(.stop 159 t17389 t17123)
(.stop 191 t17390 t17123)))
(.left true 663256835937500000000000000
(.right true 131250000000000000000000000
(.left false 718750000000000000000000000
(.stop 159 t17433 t17422)
(.stop 159 t17434 t17422))
(.left false 718750000000000000000000000
(.stop 191 t17433 t17421)
(.stop 191 t17434 t17421)))
(.left false 718750000000000000000000000
(.stop 319 t17389 t17124)
(.right true 131250000000000000000000000
(.stop 159 t17390 t17422)
(.stop 191 t17390 t17421)))))
(.right false 428750000000000000000000000
(.left true 767670898437500000000000000
(.left false 718750000000000000000000000
(.stop 127 t17391 t17123)
(.stop 159 t17392 t17123))
(.stop 159 t17372 t17123))
(.left true 767670898437500000000000000
(.left false 718750000000000000000000000
(.stop 159 t17391 t17124)
(.right true 131250000000000000000000000
(.stop 159 t17392 t17422)
(.stop 191 t17392 t17421)))
(.left false 718750000000000000000000000
(.stop 127 t17435 t17124)
(.stop 159 t17436 t17124))))))))
(.left true 614609375000000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t17359 t17277)
(.stop 127 t17360 t17277))
(.left true 524433593750000000000000000
(.stop 95 t17361 t17277)
(.left true 568334960937500000000000000
(.stop 95 t17380 t17277)
(.stop 127 t17382 t17277))))
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t17359 t17276)
(.right false 600250000000000000000000000
(.stop 159 t17360 t17407)
(.stop 159 t17360 t17408)))
(.left true 524433593750000000000000000
(.stop 127 t17361 t17276)
(.right false 600250000000000000000000000
(.stop 159 t17362 t17407)
(.stop 191 t17362 t17408)))))
(.left true 524433593750000000000000000
(.left false 687500000000000000000000000
(.right false 600250000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t17359 t17402)
(.stop 159 t17359 t17401))
(.right true 131250000000000000000000000
(.stop 159 t17359 t17404)
(.stop 191 t17359 t17403)))
(.right true 131250000000000000000000000
(.right false 600250000000000000000000000
(.stop 159 t17361 t17402)
(.stop 159 t17361 t17404))
(.right false 600250000000000000000000000
(.stop 159 t17361 t17401)
(.stop 191 t17361 t17403))))
(.left false 687500000000000000000000000
(.right false 600250000000000000000000000
(.right true 131250000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t17377 t17402)
(.stop 159 t17378 t17402))
(.left true 568334960937500000000000000
(.stop 159 t17377 t17401)
(.stop 255 t17378 t17401)))
(.right true 131250000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t17377 t17404)
(.stop 191 t17378 t17404))
(.left true 568334960937500000000000000
(.stop 191 t17377 t17403)
(.left false 656250000000000000000000000
(.stop 191 t17437 t17403)
(.stop 191 t17438 t17403)))))
(.right false 600250000000000000000000000
(.right true 131250000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t17380 t17402)
(.stop 191 t17382 t17402))
(.left true 568334960937500000000000000
(.stop 191 t17380 t17401)
(.stop 319 t17382 t17401)))
(.right true 131250000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t17380 t17404)
(.stop 255 t17382 t17404))
(.left true 568334960937500000000000000
(.stop 191 t17380 t17403)
(.left false 718750000000000000000000000
(.stop 191 t17439 t17403)
(.stop 191 t17440 t17403))))))))
(.right true 105000000000000000000000000
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.stop 95 t17365 t17277)
(.right false 600250000000000000000000000
(.stop 159 t17365 t17407)
(.left true 663256835937500000000000000
(.stop 127 t17387 t17408)
(.stop 127 t17388 t17408))))
(.right true 61250000000000000000000000
(.stop 95 t17366 t17277)
(.right false 600250000000000000000000000
(.stop 159 t17366 t17407)
(.left true 767670898437500000000000000
(.stop 127 t17429 t17408)
(.stop 95 t17430 t17408)))))
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t17385 t17277)
(.stop 127 t17386 t17277))
(.right false 600250000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t17385 t17407)
(.stop 159 t17386 t17407))
(.left true 663256835937500000000000000
(.stop 159 t17385 t17408)
(.stop 159 t17386 t17408))))
(.right true 61250000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t17371 t17277)
(.stop 95 t17372 t17277))
(.right false 600250000000000000000000000
(.left true 767670898437500000000000000
(.stop 159 t17371 t17407)
(.stop 127 t17372 t17407))
(.left true 767670898437500000000000000
(.stop 159 t17371 t17408)
(.stop 127 t17372 t17408))))))
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.left true 663256835937500000000000000
(.right true 131250000000000000000000000
(.stop 319 t17387 t17402)
(.left false 656250000000000000000000000
(.stop 159 t17425 t17401)
(.stop 191 t17426 t17401)))
(.left false 656250000000000000000000000
(.stop 159 t17427 t17302)
(.right true 131250000000000000000000000
(.stop 159 t17428 t17402)
(.stop 159 t17428 t17401))))
(.left true 663256835937500000000000000
(.right true 131250000000000000000000000
(.left false 656250000000000000000000000
(.stop 159 t17425 t17404)
(.stop 159 t17426 t17404))
(.left false 656250000000000000000000000
(.stop 191 t17425 t17403)
(.stop 255 t17426 t17403)))
(.left false 656250000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t17427 t17404)
(.stop 191 t17427 t17403))
(.right true 131250000000000000000000000
(.stop 159 t17428 t17404)
(.stop 191 t17428 t17403)))))
(.right false 600250000000000000000000000
(.left true 767670898437500000000000000
(.left false 656250000000000000000000000
(.stop 127 t17431 t17302)
(.stop 159 t17432 t17302))
(.stop 159 t17430 t17302))
(.left true 767670898437500000000000000
(.left false 656250000000000000000000000
(.stop 159 t17431 t17303)
(.right true 131250000000000000000000000
(.stop 159 t17432 t17404)
(.stop 191 t17432 t17403)))
(.left false 656250000000000000000000000
(.stop 127 t17441 t17303)
(.stop 127 t17442 t17303)))))
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.right true 131250000000000000000000000
(.left true 663256835937500000000000000
(.left false 718750000000000000000000000
(.stop 159 t17433 t17402)
(.stop 191 t17434 t17402))
(.left false 718750000000000000000000000
(.stop 159 t17389 t17402)
(.stop 191 t17390 t17402)))
(.left true 663256835937500000000000000
(.left false 718750000000000000000000000
(.stop 191 t17433 t17401)
(.stop 255 t17434 t17401))
(.left false 718750000000000000000000000
(.stop 191 t17389 t17401)
(.stop 255 t17390 t17401))))
(.right true 131250000000000000000000000
(.left true 663256835937500000000000000
(.left false 718750000000000000000000000
(.stop 191 t17433 t17404)
(.stop 191 t17434 t17404))
(.left false 718750000000000000000000000
(.stop 191 t17389 t17404)
(.stop 191 t17390 t17404)))
(.left true 663256835937500000000000000
(.left false 718750000000000000000000000
(.stop 255 t17433 t17403)
(.stop 319 t17434 t17403))
(.left false 718750000000000000000000000
(.stop 255 t17389 t17403)
(.stop 319 t17390 t17403)))))
(.right false 600250000000000000000000000
(.left true 767670898437500000000000000
(.left false 718750000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t17391 t17402)
(.stop 191 t17391 t17401))
(.right true 131250000000000000000000000
(.stop 159 t17392 t17402)
(.stop 191 t17392 t17401)))
(.left false 718750000000000000000000000
(.stop 127 t17435 t17302)
(.stop 159 t17436 t17302)))
(.left true 767670898437500000000000000
(.right true 131250000000000000000000000
(.left false 718750000000000000000000000
(.stop 159 t17391 t17404)
(.stop 191 t17392 t17404))
(.left false 718750000000000000000000000
(.stop 191 t17391 t17403)
(.stop 255 t17392 t17403)))
(.left false 718750000000000000000000000
(.stop 159 t17435 t17303)
(.right true 131250000000000000000000000
(.stop 159 t17436 t17404)
(.stop 159 t17436 t17403))))))))))))
(.left false 625000000000000000000000000
(.right false 343000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 562500000000000000000000000
(.stop 47 t17443 t17100)
(.stop 63 t17444 t17100))
(.left false 562500000000000000000000000
(.stop 63 t17443 t17101)
(.left true 942089843750000000000000000
(.stop 63 t17445 t17101)
(.stop 47 t17446 t17101))))
(.stop 47 t17447 t17241))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.left false 562500000000000000000000000
(.left true 942089843750000000000000000
(.stop 63 t17448 t17107)
(.stop 47 t17449 t17107))
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.stop 63 t17445 t17112)
(.stop 95 t17445 t17111))
(.stop 47 t17446 t17107)))
(.left false 562500000000000000000000000
(.left true 942089843750000000000000000
(.stop 95 t17448 t17109)
(.stop 47 t17449 t17109))
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t17445 t17114)
(.stop 127 t17445 t17113))
(.stop 63 t17446 t17109))))
(.right false 514500000000000000000000000
(.stop 47 t17447 t17107)
(.stop 63 t17447 t17109))))
(.right false 343000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 687500000000000000000000000
(.left true 942089843750000000000000000
(.stop 63 t17450 t17100)
(.stop 47 t17451 t17100))
(.left true 942089843750000000000000000
(.stop 95 t17452 t17100)
(.stop 63 t17453 t17100)))
(.left false 687500000000000000000000000
(.left true 942089843750000000000000000
(.right false 257250000000000000000000000
(.stop 63 t17450 t17105)
(.stop 95 t17450 t17106))
(.stop 47 t17451 t17101))
(.left true 942089843750000000000000000
(.right false 257250000000000000000000000
(.stop 95 t17452 t17105)
(.right true 105000000000000000000000000
(.stop 95 t17452 t17122)
(.stop 95 t17452 t17121)))
(.stop 63 t17453 t17101))))
(.left false 687500000000000000000000000
(.stop 47 t17454 t17241)
(.stop 63 t17455 t17241)))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.left false 687500000000000000000000000
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t17450 t17112)
(.right false 428750000000000000000000000
(.stop 95 t17450 t17123)
(.stop 95 t17450 t17124)))
(.stop 63 t17451 t17107))
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.right false 428750000000000000000000000
(.stop 95 t17452 t17395)
(.stop 127 t17452 t17396))
(.right false 428750000000000000000000000
(.stop 127 t17452 t17123)
(.stop 159 t17452 t17124)))
(.stop 95 t17453 t17107)))
(.left false 687500000000000000000000000
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.stop 127 t17450 t17114)
(.right false 600250000000000000000000000
(.stop 127 t17450 t17302)
(.stop 127 t17450 t17303)))
(.stop 63 t17451 t17109))
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t17452 t17277)
(.stop 159 t17452 t17276))
(.right false 600250000000000000000000000
(.left true 881577148437500000000000000
(.stop 127 t17456 t17302)
(.stop 95 t17457 t17302))
(.left true 881577148437500000000000000
(.stop 159 t17456 t17303)
(.stop 95 t17457 t17303))))
(.stop 127 t17453 t17109))))
(.right false 514500000000000000000000000
(.left false 687500000000000000000000000
(.stop 47 t17454 t17107)
(.stop 47 t17455 t17107))
(.left false 687500000000000000000000000
(.stop 47 t17454 t17109)
(.stop 63 t17455 t17109))))))))
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.right false 171500000000000000000000000
(.left false 875000000000000000000000000
(.left true 215937500000000000000000000
(.stop 95 t17458 t17100)
(.right false 85750000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t17459 t17327)
(.stop 95 t17460 t17327))
(.left true 310859375000000000000000000
(.stop 95 t17459 t17329)
(.left false 812500000000000000000000000
(.stop 95 t17461 t17329)
(.stop 95 t17462 t17329)))))
(.left true 215937500000000000000000000
(.stop 95 t17463 t17100)
(.right false 85750000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t17464 t17327)
(.stop 95 t17465 t17327))
(.left true 310859375000000000000000000
(.stop 95 t17464 t17329)
(.left false 937500000000000000000000000
(.stop 95 t17466 t17329)
(.stop 95 t17467 t17329))))))
(.right false 257250000000000000000000000
(.left false 875000000000000000000000000
(.left true 215937500000000000000000000
(.stop 95 t17458 t17105)
(.left true 310859375000000000000000000
(.stop 95 t17459 t17105)
(.right true 105000000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t17461 t17337)
(.stop 95 t17462 t17337))
(.right false 214375000000000000000000000
(.stop 127 t17460 t17373)
(.stop 127 t17460 t17374)))))
(.left true 215937500000000000000000000
(.stop 95 t17463 t17105)
(.right true 105000000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t17464 t17337)
(.left false 937500000000000000000000000
(.stop 127 t17466 t17337)
(.stop 127 t17467 t17337)))
(.left true 310859375000000000000000000
(.stop 95 t17464 t17336)
(.right false 214375000000000000000000000
(.stop 127 t17465 t17373)
(.stop 127 t17465 t17374))))))
(.left false 875000000000000000000000000
(.left true 215937500000000000000000000
(.stop 95 t17458 t17106)
(.right true 105000000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t17459 t17122)
(.right true 61250000000000000000000000
(.stop 95 t17460 t17384)
(.stop 127 t17460 t17383)))
(.left true 310859375000000000000000000
(.stop 95 t17459 t17121)
(.left false 812500000000000000000000000
(.stop 127 t17461 t17121)
(.stop 127 t17462 t17121)))))
(.left true 215937500000000000000000000
(.stop 95 t17463 t17106)
(.right true 105000000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t17464 t17122)
(.right true 61250000000000000000000000
(.stop 127 t17465 t17384)
(.stop 127 t17465 t17383)))
(.left true 310859375000000000000000000
(.stop 95 t17464 t17121)
(.left false 937500000000000000000000000
(.stop 127 t17466 t17121)
(.stop 127 t17467 t17121))))))))
(.right false 514500000000000000000000000
(.right true 105000000000000000000000000
(.left false 875000000000000000000000000
(.left true 215937500000000000000000000
(.stop 95 t17458 t17112)
(.right true 61250000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t17459 t17269)
(.stop 159 t17460 t17269))
(.left true 310859375000000000000000000
(.stop 95 t17459 t17268)
(.right false 428750000000000000000000000
(.stop 127 t17460 t17346)
(.stop 127 t17460 t17347)))))
(.left true 215937500000000000000000000
(.stop 95 t17463 t17112)
(.right true 61250000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t17464 t17269)
(.left false 937500000000000000000000000
(.stop 95 t17466 t17269)
(.stop 95 t17467 t17269)))
(.left true 310859375000000000000000000
(.stop 95 t17464 t17268)
(.right false 428750000000000000000000000
(.stop 127 t17465 t17346)
(.stop 127 t17465 t17347))))))
(.left true 215937500000000000000000000
(.right false 428750000000000000000000000
(.stop 127 t17468 t17123)
(.stop 127 t17468 t17124))
(.left false 875000000000000000000000000
(.left true 310859375000000000000000000
(.right false 428750000000000000000000000
(.stop 95 t17459 t17123)
(.stop 127 t17459 t17124))
(.right false 428750000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t17469 t17123)
(.stop 159 t17470 t17123))
(.right true 131250000000000000000000000
(.stop 191 t17460 t17422)
(.left true 372558593750000000000000000
(.stop 95 t17469 t17421)
(.stop 127 t17470 t17421)))))
(.right false 428750000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t17464 t17123)
(.right true 131250000000000000000000000
(.stop 159 t17465 t17420)
(.stop 159 t17465 t17419)))
(.left true 310859375000000000000000000
(.stop 95 t17464 t17124)
(.right true 131250000000000000000000000
(.stop 159 t17465 t17422)
(.stop 159 t17465 t17421)))))))
(.right true 105000000000000000000000000
(.left false 875000000000000000000000000
(.left true 215937500000000000000000000
(.stop 95 t17458 t17114)
(.right true 61250000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t17459 t17277)
(.stop 127 t17460 t17277))
(.left true 310859375000000000000000000
(.stop 95 t17459 t17276)
(.left false 812500000000000000000000000
(.stop 127 t17461 t17276)
(.stop 127 t17462 t17276)))))
(.left true 215937500000000000000000000
(.stop 95 t17463 t17114)
(.right true 61250000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t17464 t17277)
(.stop 127 t17465 t17277))
(.left true 310859375000000000000000000
(.stop 95 t17464 t17276)
(.stop 159 t17465 t17276)))))
(.left true 215937500000000000000000000
(.right true 131250000000000000000000000
(.stop 127 t17468 t17130)
(.stop 127 t17468 t17129))
(.left false 875000000000000000000000000
(.left true 310859375000000000000000000
(.right true 131250000000000000000000000
(.stop 127 t17459 t17130)
(.stop 127 t17459 t17129))
(.right true 131250000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t17469 t17130)
(.stop 191 t17470 t17130))
(.left true 372558593750000000000000000
(.stop 127 t17469 t17129)
(.right false 600250000000000000000000000
(.stop 159 t17470 t17401)
(.stop 159 t17470 t17403)))))
(.left true 310859375000000000000000000
(.right true 131250000000000000000000000
(.stop 127 t17464 t17130)
(.stop 127 t17464 t17129))
(.right true 131250000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t17471 t17130)
(.stop 159 t17472 t17130))
(.left true 372558593750000000000000000
(.stop 127 t17471 t17129)
(.stop 159 t17472 t17129)))))))))
(.left true 823437500000000000000000000
(.right false 343000000000000000000000000
(.left false 875000000000000000000000000
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.right false 85750000000000000000000000
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t17473 t17327)
(.left true 568334960937500000000000000
(.stop 95 t17474 t17327)
(.stop 95 t17475 t17327)))
(.left true 524433593750000000000000000
(.stop 95 t17476 t17327)
(.right false 42875000000000000000000000
(.stop 127 t17477 t17478)
(.stop 191 t17477 t17479))))
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t17473 t17329)
(.right true 105000000000000000000000000
(.left true 568334960937500000000000000
(.stop 95 t17474 t17364)
(.stop 127 t17475 t17364))
(.right false 128625000000000000000000000
(.stop 127 t17480 t17481)
(.stop 127 t17480 t17482))))
(.left true 524433593750000000000000000
(.stop 127 t17476 t17329)
(.right true 105000000000000000000000000
(.right false 128625000000000000000000000
(.stop 159 t17477 t17483)
(.left false 843750000000000000000000000
(.stop 127 t17484 t17485)
(.stop 127 t17486 t17485)))
(.right false 128625000000000000000000000
(.stop 127 t17477 t17481)
(.stop 159 t17477 t17482))))))
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right false 85750000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t17487 t17327)
(.stop 127 t17488 t17327))
(.right false 128625000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t17487 t17368)
(.stop 127 t17488 t17368))
(.left true 663256835937500000000000000
(.right true 105000000000000000000000000
(.stop 127 t17487 t17485)
(.stop 127 t17487 t17482))
(.left false 781250000000000000000000000
(.stop 95 t17489 t17369)
(.stop 127 t17490 t17369)))))
(.right false 85750000000000000000000000
(.left false 781250000000000000000000000
(.stop 95 t17491 t17327)
(.stop 127 t17492 t17327))
(.left true 767670898437500000000000000
(.left false 781250000000000000000000000
(.stop 95 t17493 t17329)
(.right false 128625000000000000000000000
(.stop 95 t17494 t17368)
(.stop 95 t17494 t17369)))
(.left false 781250000000000000000000000
(.stop 95 t17495 t17329)
(.stop 95 t17496 t17329)))))
(.left true 714277343750000000000000000
(.right false 85750000000000000000000000
(.left false 843750000000000000000000000
(.left true 663256835937500000000000000
(.stop 95 t17497 t17327)
(.stop 95 t17498 t17327))
(.left true 663256835937500000000000000
(.stop 127 t17499 t17327)
(.right false 42875000000000000000000000
(.stop 95 t17500 t17478)
(.stop 95 t17500 t17479))))
(.right true 105000000000000000000000000
(.left false 843750000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t17497 t17364)
(.stop 127 t17498 t17364))
(.left true 663256835937500000000000000
(.right false 128625000000000000000000000
(.stop 95 t17499 t17483)
(.stop 127 t17499 t17485))
(.right false 128625000000000000000000000
(.stop 127 t17500 t17483)
(.stop 127 t17500 t17485))))
(.right false 128625000000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t17501 t17481)
(.left true 663256835937500000000000000
(.stop 95 t17499 t17481)
(.stop 127 t17500 t17481)))
(.left false 843750000000000000000000000
(.stop 159 t17501 t17482)
(.left true 663256835937500000000000000
(.stop 127 t17499 t17482)
(.stop 127 t17500 t17482))))))
(.right false 85750000000000000000000000
(.left false 843750000000000000000000000
(.left true 767670898437500000000000000
(.stop 95 t17502 t17327)
(.stop 95 t17503 t17327))
(.left true 767670898437500000000000000
(.right false 42875000000000000000000000
(.stop 95 t17504 t17478)
(.stop 95 t17504 t17479))
(.stop 95 t17505 t17327)))
(.left false 843750000000000000000000000
(.left true 767670898437500000000000000
(.right false 128625000000000000000000000
(.stop 95 t17502 t17368)
(.stop 127 t17502 t17369))
(.stop 159 t17503 t17329))
(.left true 767670898437500000000000000
(.right false 128625000000000000000000000
(.stop 127 t17504 t17368)
(.right true 105000000000000000000000000
(.stop 127 t17504 t17485)
(.stop 127 t17504 t17482)))
(.right false 128625000000000000000000000
(.stop 95 t17505 t17368)
(.stop 127 t17505 t17369))))))))
(.left true 614609375000000000000000000
(.right false 257250000000000000000000000
(.right true 105000000000000000000000000
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t17473 t17337)
(.right true 61250000000000000000000000
(.stop 127 t17480 t17376)
(.right false 214375000000000000000000000
(.stop 127 t17480 t17506)
(.stop 127 t17480 t17507))))
(.left true 524433593750000000000000000
(.stop 127 t17476 t17337)
(.right true 61250000000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t17484 t17376)
(.stop 127 t17486 t17376))
(.right false 214375000000000000000000000
(.stop 127 t17477 t17506)
(.stop 159 t17477 t17507)))))
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t17473 t17336)
(.right false 214375000000000000000000000
(.stop 127 t17480 t17373)
(.stop 159 t17480 t17374)))
(.left true 524433593750000000000000000
(.stop 127 t17476 t17336)
(.right false 214375000000000000000000000
(.stop 159 t17477 t17373)
(.stop 191 t17477 t17374)))))
(.right true 105000000000000000000000000
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.stop 159 t17473 t17122)
(.right true 61250000000000000000000000
(.stop 127 t17480 t17384)
(.left true 568334960937500000000000000
(.stop 127 t17474 t17383)
(.stop 127 t17475 t17383))))
(.left true 524433593750000000000000000
(.right true 61250000000000000000000000
(.stop 95 t17476 t17384)
(.stop 127 t17476 t17383))
(.right true 61250000000000000000000000
(.left true 568334960937500000000000000
(.stop 95 t17508 t17384)
(.stop 127 t17509 t17384))
(.left true 568334960937500000000000000
(.stop 127 t17508 t17383)
(.stop 159 t17509 t17383)))))
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.stop 159 t17473 t17121)
(.right false 300125000000000000000000000
(.stop 255 t17480 t17379)
(.left true 568334960937500000000000000
(.stop 127 t17474 t17381)
(.stop 159 t17475 t17381))))
(.left true 524433593750000000000000000
(.stop 159 t17476 t17121)
(.right false 300125000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t17508 t17379)
(.stop 159 t17509 t17379))
(.right true 131250000000000000000000000
(.stop 191 t17477 t17511)
(.stop 191 t17477 t17510)))))))
(.right false 257250000000000000000000000
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t17487 t17376)
(.stop 127 t17488 t17376))
(.left true 663256835937500000000000000
(.left false 781250000000000000000000000
(.stop 95 t17512 t17375)
(.stop 127 t17513 t17375))
(.left false 781250000000000000000000000
(.stop 95 t17489 t17375)
(.stop 127 t17490 t17375))))
(.right false 214375000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t17487 t17373)
(.stop 127 t17488 t17373))
(.left true 663256835937500000000000000
(.stop 159 t17487 t17374)
(.stop 159 t17488 t17374))))
(.right true 105000000000000000000000000
(.left true 767670898437500000000000000
(.left false 781250000000000000000000000
(.stop 95 t17493 t17337)
(.stop 159 t17494 t17337))
(.left false 781250000000000000000000000
(.stop 95 t17495 t17337)
(.stop 95 t17496 t17337)))
(.right false 214375000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t17514 t17373)
(.stop 95 t17515 t17373))
(.left true 767670898437500000000000000
(.stop 159 t17514 t17374)
(.stop 127 t17515 t17374)))))
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left false 843750000000000000000000000
(.left true 663256835937500000000000000
(.stop 95 t17497 t17376)
(.stop 95 t17498 t17376))
(.left true 663256835937500000000000000
(.stop 127 t17499 t17376)
(.stop 127 t17500 t17376)))
(.left true 663256835937500000000000000
(.left false 843750000000000000000000000
(.stop 127 t17497 t17375)
(.stop 191 t17499 t17375))
(.left false 843750000000000000000000000
(.stop 127 t17498 t17375)
(.right false 214375000000000000000000000
(.stop 127 t17500 t17506)
(.stop 127 t17500 t17507)))))
(.right false 214375000000000000000000000
(.left true 663256835937500000000000000
(.stop 191 t17516 t17373)
(.left false 843750000000000000000000000
(.stop 127 t17498 t17373)
(.stop 127 t17500 t17373)))
(.left true 663256835937500000000000000
(.stop 255 t17516 t17374)
(.left false 843750000000000000000000000
(.stop 127 t17498 t17374)
(.stop 159 t17500 t17374)))))
(.right true 105000000000000000000000000
(.left false 843750000000000000000000000
(.left true 767670898437500000000000000
(.right true 61250000000000000000000000
(.stop 95 t17502 t17376)
(.stop 127 t17502 t17375))
(.stop 127 t17503 t17337))
(.left true 767670898437500000000000000
(.right true 61250000000000000000000000
(.stop 127 t17504 t17376)
(.right false 214375000000000000000000000
(.stop 127 t17504 t17506)
(.stop 127 t17504 t17507)))
(.right true 61250000000000000000000000
(.stop 95 t17505 t17376)
(.stop 127 t17505 t17375))))
(.right false 214375000000000000000000000
(.left false 843750000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t17502 t17373)
(.stop 95 t17503 t17373))
(.left true 767670898437500000000000000
(.stop 127 t17504 t17373)
(.stop 127 t17505 t17373)))
(.left true 767670898437500000000000000
(.left false 843750000000000000000000000
(.stop 127 t17502 t17374)
(.stop 127 t17504 t17374))
(.left false 843750000000000000000000000
(.stop 95 t17503 t17374)
(.stop 127 t17505 t17374)))))))
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t17487 t17384)
(.stop 127 t17488 t17384))
(.left true 663256835937500000000000000
(.stop 159 t17487 t17383)
(.left false 781250000000000000000000000
(.stop 127 t17489 t17383)
(.stop 127 t17490 t17383))))
(.left true 663256835937500000000000000
(.right false 300125000000000000000000000
(.stop 159 t17487 t17379)
(.left false 781250000000000000000000000
(.stop 127 t17512 t17381)
(.stop 159 t17513 t17381)))
(.right false 300125000000000000000000000
(.stop 255 t17488 t17379)
(.left false 781250000000000000000000000
(.stop 127 t17489 t17381)
(.stop 159 t17490 t17381)))))
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t17514 t17384)
(.stop 95 t17515 t17384))
(.left true 767670898437500000000000000
(.left false 781250000000000000000000000
(.stop 95 t17493 t17383)
(.stop 127 t17494 t17383))
(.stop 127 t17515 t17383)))
(.left true 767670898437500000000000000
(.left false 781250000000000000000000000
(.stop 159 t17493 t17121)
(.stop 319 t17494 t17121))
(.left false 781250000000000000000000000
(.stop 127 t17495 t17121)
(.stop 127 t17496 t17121)))))
(.right true 105000000000000000000000000
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.left false 843750000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t17497 t17384)
(.stop 127 t17498 t17384))
(.left true 663256835937500000000000000
(.stop 127 t17499 t17384)
(.stop 127 t17500 t17384)))
(.left true 663256835937500000000000000
(.left false 843750000000000000000000000
(.stop 127 t17497 t17383)
(.stop 159 t17499 t17383))
(.left false 843750000000000000000000000
(.stop 127 t17498 t17383)
(.stop 191 t17500 t17383))))
(.right true 61250000000000000000000000
(.left false 843750000000000000000000000
(.left true 767670898437500000000000000
(.stop 95 t17502 t17384)
(.stop 95 t17503 t17384))
(.left true 767670898437500000000000000
(.stop 127 t17504 t17384)
(.stop 95 t17505 t17384)))
(.left false 843750000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t17502 t17383)
(.stop 127 t17503 t17383))
(.left true 767670898437500000000000000
(.stop 159 t17504 t17383)
(.stop 127 t17505 t17383)))))
(.left true 714277343750000000000000000
(.right false 300125000000000000000000000
(.left true 663256835937500000000000000
(.left false 843750000000000000000000000
(.stop 159 t17497 t17379)
(.stop 159 t17499 t17379))
(.left false 843750000000000000000000000
(.stop 159 t17498 t17379)
(.stop 159 t17500 t17379)))
(.left true 663256835937500000000000000
(.left false 843750000000000000000000000
(.stop 159 t17497 t17381)
(.stop 159 t17499 t17381))
(.left false 843750000000000000000000000
(.stop 159 t17498 t17381)
(.stop 191 t17500 t17381))))
(.left true 767670898437500000000000000
(.left false 843750000000000000000000000
(.right false 300125000000000000000000000
(.stop 127 t17502 t17379)
(.stop 159 t17502 t17381))
(.right false 300125000000000000000000000
(.stop 159 t17504 t17379)
(.stop 159 t17504 t17381)))
(.left false 843750000000000000000000000
(.stop 159 t17503 t17121)
(.right false 300125000000000000000000000
(.stop 127 t17505 t17379)
(.stop 159 t17505 t17381))))))))))
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.right false 85750000000000000000000000
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t17517 t17327)
(.right false 42875000000000000000000000
(.stop 127 t17518 t17478)
(.left false 906250000000000000000000000
(.stop 127 t17519 t17479)
(.stop 127 t17520 t17479))))
(.left true 524433593750000000000000000
(.stop 95 t17521 t17327)
(.right false 42875000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t17522 t17478)
(.stop 95 t17523 t17478))
(.left false 968750000000000000000000000
(.stop 127 t17522 t17479)
(.stop 127 t17523 t17479)))))
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.stop 255 t17517 t17329)
(.right true 105000000000000000000000000
(.right false 128625000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t17519 t17483)
(.stop 127 t17520 t17483))
(.left false 906250000000000000000000000
(.stop 127 t17519 t17485)
(.stop 159 t17520 t17485)))
(.right false 128625000000000000000000000
(.stop 159 t17518 t17481)
(.stop 159 t17518 t17482))))
(.left true 524433593750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t17521 t17364)
(.stop 95 t17521 t17363))
(.right true 105000000000000000000000000
(.right false 128625000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t17522 t17483)
(.stop 127 t17523 t17483))
(.left false 968750000000000000000000000
(.stop 159 t17522 t17485)
(.stop 159 t17523 t17485)))
(.right false 128625000000000000000000000
(.stop 159 t17524 t17481)
(.stop 159 t17524 t17482))))))
(.left false 937500000000000000000000000
(.right false 85750000000000000000000000
(.left true 714277343750000000000000000
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.right false 42875000000000000000000000
(.stop 95 t17525 t17478)
(.stop 127 t17525 t17479))
(.right false 42875000000000000000000000
(.stop 127 t17526 t17478)
(.stop 127 t17526 t17479)))
(.left true 663256835937500000000000000
(.right false 42875000000000000000000000
(.stop 127 t17527 t17478)
(.stop 127 t17527 t17479))
(.right false 42875000000000000000000000
(.left true 688470458984375000000000000
(.stop 127 t17528 t17478)
(.stop 127 t17529 t17478))
(.left true 688470458984375000000000000
(.stop 127 t17528 t17479)
(.left false 921875000000000000000000000
(.stop 127 t17530 t17479)
(.stop 127 t17531 t17479))))))
(.left false 906250000000000000000000000
(.left true 767670898437500000000000000
(.right false 42875000000000000000000000
(.stop 127 t17532 t17478)
(.stop 127 t17532 t17479))
(.stop 191 t17533 t17327))
(.left true 767670898437500000000000000
(.right false 42875000000000000000000000
(.left true 740677490234375000000000000
(.stop 127 t17534 t17478)
(.stop 127 t17535 t17478))
(.left true 740677490234375000000000000
(.left false 921875000000000000000000000
(.stop 127 t17536 t17479)
(.stop 127 t17537 t17479))
(.stop 159 t17535 t17479)))
(.right false 42875000000000000000000000
(.stop 127 t17538 t17478)
(.left true 795257568359375000000000000
(.stop 127 t17539 t17479)
(.stop 95 t17540 t17479))))))
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.right false 128625000000000000000000000
(.stop 127 t17525 t17483)
(.stop 159 t17525 t17485))
(.right false 128625000000000000000000000
(.stop 127 t17526 t17483)
(.right true 61250000000000000000000000
(.stop 127 t17526 t17543)
(.stop 127 t17526 t17542))))
(.left true 663256835937500000000000000
(.right false 128625000000000000000000000
(.stop 127 t17527 t17483)
(.right true 61250000000000000000000000
(.stop 127 t17527 t17543)
(.stop 127 t17527 t17542)))
(.right false 128625000000000000000000000
(.right true 61250000000000000000000000
(.stop 159 t17541 t17545)
(.stop 159 t17541 t17544))
(.right true 61250000000000000000000000
(.left true 688470458984375000000000000
(.stop 127 t17528 t17543)
(.stop 127 t17529 t17543))
(.stop 159 t17541 t17542)))))
(.right false 128625000000000000000000000
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t17525 t17481)
(.stop 127 t17526 t17481))
(.left true 663256835937500000000000000
(.stop 127 t17527 t17481)
(.stop 159 t17541 t17481)))
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t17525 t17482)
(.stop 127 t17526 t17482))
(.left true 663256835937500000000000000
(.stop 127 t17527 t17482)
(.stop 159 t17541 t17482)))))
(.left false 906250000000000000000000000
(.right true 105000000000000000000000000
(.left true 767670898437500000000000000
(.right false 128625000000000000000000000
(.stop 127 t17532 t17483)
(.right true 61250000000000000000000000
(.stop 127 t17532 t17543)
(.stop 127 t17532 t17542)))
(.right false 128625000000000000000000000
(.stop 127 t17533 t17483)
(.stop 127 t17533 t17485)))
(.right false 128625000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t17532 t17481)
(.stop 95 t17533 t17481))
(.left true 767670898437500000000000000
(.stop 127 t17532 t17482)
(.stop 127 t17533 t17482))))
(.right true 105000000000000000000000000
(.left true 767670898437500000000000000
(.right false 128625000000000000000000000
(.left true 740677490234375000000000000
(.right true 61250000000000000000000000
(.stop 127 t17534 t17545)
(.stop 127 t17534 t17544))
(.left false 921875000000000000000000000
(.stop 127 t17547 t17483)
(.stop 127 t17548 t17483)))
(.right true 61250000000000000000000000
(.left true 740677490234375000000000000
(.stop 127 t17534 t17543)
(.stop 127 t17535 t17543))
(.stop 159 t17546 t17542)))
(.right false 128625000000000000000000000
(.left true 795257568359375000000000000
(.stop 127 t17539 t17483)
(.stop 95 t17540 t17483))
(.right true 61250000000000000000000000
(.stop 127 t17538 t17543)
(.stop 127 t17538 t17542))))
(.right false 128625000000000000000000000
(.left true 767670898437500000000000000
(.stop 159 t17546 t17481)
(.stop 127 t17538 t17481))
(.left true 767670898437500000000000000
(.stop 159 t17546 t17482)
(.stop 127 t17538 t17482)))))))
(.right false 85750000000000000000000000
(.left true 714277343750000000000000000
(.left false 968750000000000000000000000
(.left true 663256835937500000000000000
(.right false 42875000000000000000000000
(.stop 127 t17549 t17478)
(.stop 127 t17549 t17479))
(.right false 42875000000000000000000000
(.left false 953125000000000000000000000
(.stop 127 t17550 t17478)
(.left true 688470458984375000000000000
(.stop 127 t17551 t17478)
(.stop 127 t17552 t17478)))
(.left false 953125000000000000000000000
(.left true 688470458984375000000000000
(.stop 127 t17553 t17479)
(.stop 127 t17554 t17479))
(.left true 688470458984375000000000000
(.stop 127 t17551 t17479)
(.right true 105000000000000000000000000
(.stop 127 t17552 t17556)
(.stop 127 t17552 t17555))))))
(.left true 663256835937500000000000000
(.right false 42875000000000000000000000
(.stop 127 t17557 t17478)
(.stop 127 t17557 t17479))
(.right false 42875000000000000000000000
(.left false 984375000000000000000000000
(.left true 688470458984375000000000000
(.stop 127 t17558 t17478)
(.stop 127 t17559 t17478))
(.left true 688470458984375000000000000
(.stop 127 t17560 t17478)
(.stop 127 t17561 t17478)))
(.left false 984375000000000000000000000
(.left true 688470458984375000000000000
(.stop 127 t17558 t17479)
(.right true 105000000000000000000000000
(.stop 127 t17559 t17556)
(.stop 127 t17559 t17555)))
(.right true 105000000000000000000000000
(.left true 688470458984375000000000000
(.stop 127 t17560 t17556)
(.stop 127 t17561 t17556))
(.stop 127 t17562 t17555))))))
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.right false 42875000000000000000000000
(.left false 953125000000000000000000000
(.stop 127 t17563 t17478)
(.left true 740677490234375000000000000
(.stop 127 t17564 t17478)
(.stop 127 t17565 t17478)))
(.left false 953125000000000000000000000
(.left true 740677490234375000000000000
(.stop 127 t17566 t17479)
(.stop 127 t17567 t17479))
(.left true 740677490234375000000000000
(.right true 105000000000000000000000000
(.stop 127 t17564 t17556)
(.stop 127 t17564 t17555))
(.right true 105000000000000000000000000
(.stop 127 t17565 t17556)
(.stop 127 t17565 t17555)))))
(.right false 42875000000000000000000000
(.left false 953125000000000000000000000
(.stop 127 t17568 t17478)
(.stop 127 t17569 t17478))
(.left false 953125000000000000000000000
(.stop 127 t17568 t17479)
(.left true 795257568359375000000000000
(.stop 127 t17570 t17479)
(.stop 95 t17571 t17479)))))
(.left true 767670898437500000000000000
(.right false 42875000000000000000000000
(.left false 984375000000000000000000000
(.left true 740677490234375000000000000
(.stop 127 t17572 t17478)
(.stop 127 t17573 t17478))
(.left true 740677490234375000000000000
(.stop 127 t17574 t17478)
(.stop 127 t17575 t17478)))
(.left false 984375000000000000000000000
(.left true 740677490234375000000000000
(.right true 105000000000000000000000000
(.stop 127 t17572 t17556)
(.stop 127 t17572 t17555))
(.right true 105000000000000000000000000
(.stop 127 t17573 t17556)
(.stop 127 t17573 t17555)))
(.left true 740677490234375000000000000
(.right true 105000000000000000000000000
(.right false 64312500000000000000000000
(.stop 127 t17574 t17576)
(.stop 127 t17574 t17577))
(.stop 127 t17574 t17555))
(.right true 105000000000000000000000000
(.stop 191 t17575 t17556)
(.stop 127 t17575 t17555)))))
(.right false 42875000000000000000000000
(.left false 984375000000000000000000000
(.left true 795257568359375000000000000
(.stop 127 t17578 t17478)
(.stop 95 t17579 t17478))
(.left true 795257568359375000000000000
(.stop 127 t17580 t17478)
(.stop 95 t17581 t17478)))
(.left false 984375000000000000000000000
(.left true 795257568359375000000000000
(.stop 159 t17578 t17479)
(.stop 127 t17579 t17479))
(.left true 795257568359375000000000000
(.right true 105000000000000000000000000
(.stop 127 t17580 t17556)
(.stop 127 t17580 t17555))
(.stop 127 t17581 t17479)))))))
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.left false 968750000000000000000000000
(.left true 663256835937500000000000000
(.right false 128625000000000000000000000
(.stop 127 t17549 t17483)
(.right true 61250000000000000000000000
(.stop 127 t17549 t17543)
(.stop 127 t17549 t17542)))
(.right false 128625000000000000000000000
(.right true 61250000000000000000000000
(.left false 953125000000000000000000000
(.stop 127 t17550 t17545)
(.stop 159 t17587 t17545))
(.left true 688470458984375000000000000
(.stop 127 t17585 t17544)
(.stop 127 t17586 t17544)))
(.right true 61250000000000000000000000
(.left true 688470458984375000000000000
(.stop 127 t17585 t17543)
(.left false 953125000000000000000000000
(.stop 127 t17554 t17543)
(.stop 127 t17552 t17543)))
(.stop 159 t17582 t17542))))
(.left true 663256835937500000000000000
(.right false 128625000000000000000000000
(.stop 159 t17557 t17483)
(.right true 61250000000000000000000000
(.stop 127 t17557 t17543)
(.stop 127 t17557 t17542)))
(.right false 128625000000000000000000000
(.right true 61250000000000000000000000
(.left false 984375000000000000000000000
(.left true 688470458984375000000000000
(.stop 127 t17558 t17545)
(.stop 127 t17559 t17545))
(.left true 688470458984375000000000000
(.stop 127 t17560 t17545)
(.stop 127 t17561 t17545)))
(.left false 984375000000000000000000000
(.stop 127 t17583 t17544)
(.stop 127 t17562 t17544)))
(.right true 61250000000000000000000000
(.left false 984375000000000000000000000
(.left true 688470458984375000000000000
(.stop 127 t17558 t17543)
(.stop 127 t17559 t17543))
(.left true 688470458984375000000000000
(.stop 127 t17560 t17543)
(.stop 127 t17561 t17543)))
(.stop 191 t17584 t17542)))))
(.right false 128625000000000000000000000
(.left false 968750000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t17549 t17481)
(.stop 159 t17582 t17481))
(.left true 663256835937500000000000000
(.stop 127 t17557 t17481)
(.left false 984375000000000000000000000
(.stop 127 t17583 t17481)
(.stop 127 t17562 t17481))))
(.left false 968750000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t17549 t17482)
(.stop 159 t17582 t17482))
(.left true 663256835937500000000000000
(.stop 127 t17557 t17482)
(.stop 159 t17584 t17482)))))
(.left false 968750000000000000000000000
(.right true 105000000000000000000000000
(.left true 767670898437500000000000000
(.right false 128625000000000000000000000
(.right true 61250000000000000000000000
(.left false 953125000000000000000000000
(.stop 127 t17563 t17545)
(.stop 159 t17590 t17545))
(.left false 953125000000000000000000000
(.stop 127 t17563 t17544)
(.stop 127 t17590 t17544)))
(.right true 61250000000000000000000000
(.left false 953125000000000000000000000
(.stop 127 t17563 t17543)
(.left true 740677490234375000000000000
(.stop 127 t17564 t17543)
(.stop 127 t17565 t17543)))
(.stop 159 t17588 t17542)))
(.right false 128625000000000000000000000
(.left false 953125000000000000000000000
(.stop 159 t17568 t17483)
(.left true 795257568359375000000000000
(.stop 127 t17570 t17483)
(.stop 127 t17571 t17483)))
(.right true 61250000000000000000000000
(.left false 953125000000000000000000000
(.stop 127 t17568 t17543)
(.stop 127 t17569 t17543))
(.stop 159 t17589 t17542))))
(.right false 128625000000000000000000000
(.left true 767670898437500000000000000
(.stop 191 t17588 t17481)
(.stop 159 t17589 t17481))
(.left true 767670898437500000000000000
(.stop 159 t17588 t17482)
(.stop 159 t17589 t17482))))
(.right true 105000000000000000000000000
(.left true 767670898437500000000000000
(.right false 128625000000000000000000000
(.right true 61250000000000000000000000
(.left false 984375000000000000000000000
(.left true 740677490234375000000000000
(.stop 127 t17572 t17545)
(.stop 127 t17573 t17545))
(.left true 740677490234375000000000000
(.stop 127 t17574 t17545)
(.stop 127 t17575 t17545)))
(.left false 984375000000000000000000000
(.stop 127 t17591 t17544)
(.stop 127 t17592 t17544)))
(.right true 61250000000000000000000000
(.left false 984375000000000000000000000
(.left true 740677490234375000000000000
(.stop 127 t17572 t17543)
(.stop 127 t17573 t17543))
(.left true 740677490234375000000000000
(.stop 159 t17574 t17543)
(.stop 159 t17575 t17543)))
(.left false 984375000000000000000000000
(.stop 127 t17591 t17542)
(.stop 127 t17592 t17542))))
(.right false 128625000000000000000000000
(.left false 984375000000000000000000000
(.left true 795257568359375000000000000
(.right true 61250000000000000000000000
(.stop 127 t17578 t17545)
(.stop 127 t17578 t17544))
(.stop 127 t17579 t17483))
(.left true 795257568359375000000000000
(.right true 61250000000000000000000000
(.stop 127 t17580 t17545)
(.stop 127 t17580 t17544))
(.stop 127 t17581 t17483)))
(.right true 61250000000000000000000000
(.left false 984375000000000000000000000
(.left true 795257568359375000000000000
(.stop 127 t17578 t17543)
(.stop 127 t17579 t17543))
(.left true 795257568359375000000000000
(.stop 127 t17580 t17543)
(.stop 127 t17581 t17543)))
(.left false 984375000000000000000000000
(.stop 127 t17593 t17542)
(.stop 127 t17594 t17542)))))
(.right false 128625000000000000000000000
(.left true 767670898437500000000000000
(.left false 984375000000000000000000000
(.stop 127 t17591 t17481)
(.stop 127 t17592 t17481))
(.left false 984375000000000000000000000
(.stop 127 t17593 t17481)
(.stop 127 t17594 t17481)))
(.left true 767670898437500000000000000
(.stop 159 t17595 t17482)
(.stop 159 t17596 t17482)))))))))
(.left true 614609375000000000000000000
(.right false 257250000000000000000000000
(.right true 105000000000000000000000000
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.stop 159 t17517 t17337)
(.right true 61250000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t17519 t17376)
(.stop 127 t17520 t17376))
(.right false 214375000000000000000000000
(.stop 159 t17518 t17506)
(.stop 159 t17518 t17507))))
(.left true 524433593750000000000000000
(.stop 159 t17521 t17337)
(.right true 61250000000000000000000000
(.left false 968750000000000000000000000
(.stop 159 t17522 t17376)
(.stop 127 t17523 t17376))
(.right false 214375000000000000000000000
(.stop 159 t17524 t17506)
(.stop 159 t17524 t17507)))))
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t17517 t17336)
(.right false 214375000000000000000000000
(.stop 191 t17518 t17373)
(.stop 255 t17518 t17374)))
(.left true 524433593750000000000000000
(.stop 127 t17521 t17336)
(.right false 214375000000000000000000000
(.stop 159 t17524 t17373)
(.stop 159 t17524 t17374)))))
(.right true 105000000000000000000000000
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.right true 61250000000000000000000000
(.stop 95 t17517 t17384)
(.stop 127 t17517 t17383))
(.right true 61250000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t17519 t17384)
(.stop 159 t17520 t17384))
(.left false 906250000000000000000000000
(.stop 159 t17519 t17383)
(.stop 159 t17520 t17383))))
(.right true 61250000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t17521 t17384)
(.left false 968750000000000000000000000
(.stop 159 t17522 t17384)
(.stop 159 t17523 t17384)))
(.left true 524433593750000000000000000
(.stop 127 t17521 t17383)
(.left false 968750000000000000000000000
(.stop 159 t17522 t17383)
(.stop 159 t17523 t17383)))))
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.stop 159 t17517 t17121)
(.right false 300125000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t17597 t17379)
(.stop 159 t17598 t17379))
(.right true 131250000000000000000000000
(.stop 159 t17518 t17511)
(.stop 159 t17518 t17510))))
(.left true 524433593750000000000000000
(.stop 127 t17521 t17121)
(.right false 300125000000000000000000000
(.stop 191 t17524 t17379)
(.right true 131250000000000000000000000
(.stop 159 t17524 t17511)
(.stop 159 t17524 t17510)))))))
(.right false 257250000000000000000000000
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t17525 t17376)
(.right false 214375000000000000000000000
(.stop 127 t17526 t17599)
(.stop 127 t17526 t17600)))
(.left true 663256835937500000000000000
(.right false 214375000000000000000000000
(.stop 127 t17527 t17599)
(.stop 127 t17527 t17600))
(.right false 214375000000000000000000000
(.left true 688470458984375000000000000
(.stop 127 t17528 t17599)
(.stop 127 t17529 t17599))
(.right true 32812500000000000000000000
(.stop 127 t17541 t17602)
(.stop 127 t17541 t17601)))))
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.right false 214375000000000000000000000
(.stop 127 t17525 t17506)
(.stop 127 t17525 t17507))
(.right false 214375000000000000000000000
(.stop 127 t17526 t17506)
(.stop 127 t17526 t17507)))
(.left true 663256835937500000000000000
(.right false 214375000000000000000000000
(.stop 127 t17527 t17506)
(.stop 127 t17527 t17507))
(.right false 214375000000000000000000000
(.stop 159 t17541 t17506)
(.stop 159 t17541 t17507)))))
(.right false 214375000000000000000000000
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t17525 t17373)
(.stop 159 t17526 t17373))
(.left true 663256835937500000000000000
(.stop 127 t17527 t17373)
(.stop 159 t17541 t17373)))
(.left true 663256835937500000000000000
(.left false 906250000000000000000000000
(.stop 127 t17525 t17374)
(.stop 127 t17527 t17374))
(.left false 906250000000000000000000000
(.stop 159 t17526 t17374)
(.stop 159 t17541 t17374)))))
(.right true 105000000000000000000000000
(.left false 906250000000000000000000000
(.right true 61250000000000000000000000
(.left true 767670898437500000000000000
(.right false 214375000000000000000000000
(.stop 127 t17532 t17599)
(.stop 127 t17532 t17600))
(.stop 127 t17533 t17376))
(.left true 767670898437500000000000000
(.right false 214375000000000000000000000
(.stop 127 t17532 t17506)
(.stop 127 t17532 t17507))
(.right false 214375000000000000000000000
(.stop 127 t17533 t17506)
(.stop 127 t17533 t17507))))
(.right true 61250000000000000000000000
(.left true 767670898437500000000000000
(.right false 214375000000000000000000000
(.left true 740677490234375000000000000
(.stop 127 t17534 t17599)
(.stop 127 t17535 t17599))
(.left true 740677490234375000000000000
(.stop 159 t17534 t17600)
(.stop 127 t17535 t17600)))
(.right false 214375000000000000000000000
(.stop 127 t17538 t17599)
(.stop 159 t17538 t17600)))
(.left true 767670898437500000000000000
(.right false 214375000000000000000000000
(.stop 159 t17546 t17506)
(.stop 159 t17546 t17507))
(.right false 214375000000000000000000000
(.stop 127 t17538 t17506)
(.stop 127 t17538 t17507)))))
(.right false 214375000000000000000000000
(.left false 906250000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t17532 t17373)
(.stop 127 t17533 t17373))
(.left true 767670898437500000000000000
(.stop 159 t17546 t17373)
(.stop 127 t17538 t17373)))
(.left false 906250000000000000000000000
(.left true 767670898437500000000000000
(.stop 159 t17532 t17374)
(.stop 127 t17533 t17374))
(.left true 767670898437500000000000000
(.stop 159 t17546 t17374)
(.stop 159 t17538 t17374))))))
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left false 968750000000000000000000000
(.left true 663256835937500000000000000
(.right true 32812500000000000000000000
(.stop 127 t17549 t17604)
(.stop 127 t17549 t17603))
(.right false 214375000000000000000000000
(.left true 688470458984375000000000000
(.stop 127 t17585 t17599)
(.left false 953125000000000000000000000
(.stop 127 t17554 t17599)
(.stop 127 t17552 t17599)))
(.right true 32812500000000000000000000
(.left true 688470458984375000000000000
(.stop 127 t17585 t17602)
(.stop 127 t17586 t17602))
(.stop 127 t17582 t17601))))
(.left true 663256835937500000000000000
(.right true 32812500000000000000000000
(.stop 127 t17557 t17604)
(.stop 127 t17557 t17603))
(.right true 32812500000000000000000000
(.left false 984375000000000000000000000
(.left true 688470458984375000000000000
(.stop 127 t17558 t17604)
(.stop 127 t17559 t17604))
(.left true 688470458984375000000000000
(.stop 127 t17560 t17604)
(.stop 127 t17561 t17604)))
(.right false 214375000000000000000000000
(.stop 159 t17584 t17605)
(.stop 127 t17584 t17601)))))
(.left false 968750000000000000000000000
(.left true 663256835937500000000000000
(.right false 214375000000000000000000000
(.stop 127 t17549 t17506)
(.stop 127 t17549 t17507))
(.right false 214375000000000000000000000
(.stop 159 t17582 t17506)
(.stop 159 t17582 t17507)))
(.left true 663256835937500000000000000
(.right false 214375000000000000000000000
(.stop 127 t17557 t17506)
(.stop 127 t17557 t17507))
(.right false 214375000000000000000000000
(.stop 159 t17584 t17506)
(.stop 159 t17584 t17507)))))
(.right false 214375000000000000000000000
(.left false 968750000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t17549 t17373)
(.stop 159 t17582 t17373))
(.left true 663256835937500000000000000
(.stop 127 t17557 t17373)
(.stop 159 t17584 t17373)))
(.left false 968750000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t17549 t17374)
(.stop 159 t17582 t17374))
(.left true 663256835937500000000000000
(.stop 127 t17557 t17374)
(.stop 159 t17584 t17374)))))
(.right true 105000000000000000000000000
(.left false 968750000000000000000000000
(.right true 61250000000000000000000000
(.left true 767670898437500000000000000
(.right false 214375000000000000000000000
(.left false 953125000000000000000000000
(.left true 740677490234375000000000000
(.stop 127 t17566 t17599)
(.stop 127 t17567 t17599))
(.left true 740677490234375000000000000
(.stop 127 t17564 t17599)
(.stop 127 t17565 t17599)))
(.left false 953125000000000000000000000
(.left true 740677490234375000000000000
(.stop 127 t17566 t17600)
(.stop 127 t17567 t17600))
(.left true 740677490234375000000000000
(.stop 159 t17564 t17600)
(.stop 159 t17565 t17600))))
(.right false 214375000000000000000000000
(.left false 953125000000000000000000000
(.stop 127 t17568 t17599)
(.stop 159 t17569 t17599))
(.left false 953125000000000000000000000
(.stop 127 t17568 t17600)
(.left true 795257568359375000000000000
(.stop 127 t17570 t17600)
(.stop 127 t17571 t17600)))))
(.left true 767670898437500000000000000
(.right false 214375000000000000000000000
(.stop 159 t17588 t17506)
(.stop 159 t17588 t17507))
(.right false 214375000000000000000000000
(.stop 159 t17589 t17506)
(.stop 159 t17589 t17507))))
(.right true 61250000000000000000000000
(.left true 767670898437500000000000000
(.right false 214375000000000000000000000
(.left false 984375000000000000000000000
(.left true 740677490234375000000000000
(.stop 159 t17572 t17599)
(.stop 159 t17573 t17599))
(.left true 740677490234375000000000000
(.right true 32812500000000000000000000
(.stop 127 t17574 t17606)
(.stop 127 t17574 t17605))
(.right true 32812500000000000000000000
(.stop 127 t17575 t17606)
(.stop 127 t17575 t17605))))
(.left false 984375000000000000000000000
(.right true 32812500000000000000000000
(.stop 127 t17591 t17602)
(.stop 127 t17591 t17601))
(.right true 32812500000000000000000000
(.stop 159 t17592 t17602)
(.stop 127 t17592 t17601))))
(.right false 214375000000000000000000000
(.left false 984375000000000000000000000
(.left true 795257568359375000000000000
(.stop 127 t17578 t17599)
(.stop 127 t17579 t17599))
(.left true 795257568359375000000000000
(.stop 159 t17580 t17599)
(.stop 127 t17581 t17599)))
(.left false 984375000000000000000000000
(.left true 795257568359375000000000000
(.stop 127 t17578 t17600)
(.stop 127 t17579 t17600))
(.left true 795257568359375000000000000
(.right true 32812500000000000000000000
(.stop 127 t17580 t17602)
(.stop 127 t17580 t17601))
(.stop 127 t17581 t17600)))))
(.left true 767670898437500000000000000
(.right false 214375000000000000000000000
(.stop 159 t17595 t17506)
(.stop 159 t17595 t17507))
(.right false 214375000000000000000000000
(.stop 159 t17596 t17506)
(.stop 159 t17596 t17507)))))
(.right false 214375000000000000000000000
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.stop 159 t17588 t17373)
(.stop 159 t17589 t17373))
(.left true 767670898437500000000000000
(.stop 159 t17595 t17373)
(.stop 159 t17596 t17373)))
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.stop 159 t17588 t17374)
(.stop 159 t17589 t17374))
(.left true 767670898437500000000000000
(.stop 159 t17595 t17374)
(.stop 159 t17596 t17374)))))))
(.left false 937500000000000000000000000
(.right true 105000000000000000000000000
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t17525 t17384)
(.right true 32812500000000000000000000
(.stop 127 t17526 t17611)
(.stop 127 t17526 t17610)))
(.left true 663256835937500000000000000
(.right true 32812500000000000000000000
(.stop 127 t17527 t17611)
(.stop 127 t17527 t17610))
(.right true 32812500000000000000000000
(.left true 688470458984375000000000000
(.stop 127 t17528 t17611)
(.stop 127 t17529 t17611))
(.stop 159 t17541 t17610))))
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t17525 t17383)
(.right false 300125000000000000000000000
(.stop 159 t17526 t17608)
(.stop 159 t17526 t17609)))
(.left true 663256835937500000000000000
(.stop 191 t17527 t17383)
(.right false 300125000000000000000000000
(.stop 159 t17541 t17608)
(.stop 159 t17541 t17609)))))
(.right true 61250000000000000000000000
(.left false 906250000000000000000000000
(.left true 767670898437500000000000000
(.right true 32812500000000000000000000
(.stop 127 t17532 t17611)
(.stop 127 t17532 t17610))
(.stop 127 t17533 t17384))
(.left true 767670898437500000000000000
(.right true 32812500000000000000000000
(.left true 740677490234375000000000000
(.stop 127 t17534 t17611)
(.stop 127 t17535 t17611))
(.stop 159 t17546 t17610))
(.right true 32812500000000000000000000
(.stop 127 t17538 t17611)
(.stop 127 t17538 t17610))))
(.left false 906250000000000000000000000
(.left true 767670898437500000000000000
(.right false 300125000000000000000000000
(.stop 127 t17532 t17608)
(.stop 127 t17532 t17609))
(.stop 159 t17533 t17383))
(.left true 767670898437500000000000000
(.right false 300125000000000000000000000
(.stop 159 t17546 t17608)
(.stop 159 t17546 t17609))
(.right false 300125000000000000000000000
(.stop 127 t17538 t17608)
(.stop 127 t17538 t17609))))))
(.left true 714277343750000000000000000
(.right false 300125000000000000000000000
(.left true 663256835937500000000000000
(.left false 906250000000000000000000000
(.stop 159 t17525 t17379)
(.stop 159 t17527 t17379))
(.left false 906250000000000000000000000
(.stop 191 t17526 t17379)
(.stop 191 t17541 t17379)))
(.left true 663256835937500000000000000
(.right true 131250000000000000000000000
(.stop 191 t17607 t17511)
(.stop 191 t17607 t17510))
(.left false 906250000000000000000000000
(.stop 255 t17526 t17381)
(.right true 131250000000000000000000000
(.stop 159 t17541 t17511)
(.stop 159 t17541 t17510)))))
(.left true 767670898437500000000000000
(.right false 300125000000000000000000000
(.left false 906250000000000000000000000
(.stop 159 t17532 t17379)
(.stop 191 t17546 t17379))
(.left false 906250000000000000000000000
(.stop 191 t17532 t17381)
(.stop 191 t17546 t17381)))
(.left false 906250000000000000000000000
(.right false 300125000000000000000000000
(.stop 159 t17533 t17379)
(.stop 159 t17533 t17381))
(.right false 300125000000000000000000000
(.stop 159 t17538 t17379)
(.stop 159 t17538 t17381))))))
(.right true 105000000000000000000000000
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.left false 968750000000000000000000000
(.left true 663256835937500000000000000
(.right true 32812500000000000000000000
(.stop 127 t17549 t17611)
(.stop 127 t17549 t17610))
(.right true 32812500000000000000000000
(.left true 688470458984375000000000000
(.stop 127 t17585 t17611)
(.left false 953125000000000000000000000
(.stop 127 t17554 t17611)
(.stop 127 t17552 t17611)))
(.right false 300125000000000000000000000
(.stop 127 t17582 t17613)
(.stop 127 t17582 t17614))))
(.left true 663256835937500000000000000
(.right true 32812500000000000000000000
(.stop 127 t17557 t17611)
(.stop 127 t17557 t17610))
(.right true 32812500000000000000000000
(.left false 984375000000000000000000000
(.left true 688470458984375000000000000
(.stop 127 t17558 t17611)
(.stop 127 t17559 t17611))
(.left true 688470458984375000000000000
(.stop 127 t17560 t17611)
(.stop 127 t17561 t17611)))
(.right false 300125000000000000000000000
(.stop 127 t17584 t17613)
(.stop 127 t17584 t17614)))))
(.left false 968750000000000000000000000
(.left true 663256835937500000000000000
(.stop 191 t17549 t17383)
(.right false 300125000000000000000000000
(.stop 159 t17582 t17608)
(.stop 159 t17582 t17609)))
(.left true 663256835937500000000000000
(.stop 159 t17557 t17383)
(.right false 300125000000000000000000000
(.stop 159 t17584 t17608)
(.stop 159 t17584 t17609)))))
(.right true 61250000000000000000000000
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.right true 32812500000000000000000000
(.left false 953125000000000000000000000
(.stop 159 t17563 t17611)
(.left true 740677490234375000000000000
(.stop 127 t17564 t17611)
(.stop 127 t17565 t17611)))
(.left true 740677490234375000000000000
(.stop 159 t17615 t17610)
(.stop 127 t17616 t17610)))
(.right true 32812500000000000000000000
(.left false 953125000000000000000000000
(.stop 127 t17568 t17611)
(.stop 127 t17569 t17611))
(.left false 953125000000000000000000000
(.stop 127 t17568 t17610)
(.stop 127 t17569 t17610))))
(.left true 767670898437500000000000000
(.right true 32812500000000000000000000
(.left false 984375000000000000000000000
(.left true 740677490234375000000000000
(.stop 127 t17572 t17611)
(.stop 127 t17573 t17611))
(.left true 740677490234375000000000000
(.stop 159 t17574 t17611)
(.stop 159 t17575 t17611)))
(.left false 984375000000000000000000000
(.stop 127 t17591 t17610)
(.stop 159 t17592 t17610)))
(.right true 32812500000000000000000000
(.left false 984375000000000000000000000
(.left true 795257568359375000000000000
(.stop 127 t17578 t17611)
(.stop 127 t17579 t17611))
(.left true 795257568359375000000000000
(.stop 127 t17580 t17611)
(.stop 127 t17581 t17611)))
(.left false 984375000000000000000000000
(.stop 127 t17593 t17610)
(.stop 127 t17594 t17610)))))
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.right false 300125000000000000000000000
(.stop 159 t17588 t17608)
(.stop 159 t17588 t17609))
(.right false 300125000000000000000000000
(.stop 159 t17589 t17608)
(.stop 159 t17589 t17609)))
(.left true 767670898437500000000000000
(.right false 300125000000000000000000000
(.stop 159 t17595 t17608)
(.stop 159 t17595 t17609))
(.right false 300125000000000000000000000
(.stop 159 t17596 t17608)
(.stop 159 t17596 t17609))))))
(.left true 714277343750000000000000000
(.right false 300125000000000000000000000
(.left false 968750000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t17549 t17379)
(.stop 191 t17582 t17379))
(.left true 663256835937500000000000000
(.stop 127 t17557 t17379)
(.stop 191 t17584 t17379)))
(.left true 663256835937500000000000000
(.right true 131250000000000000000000000
(.stop 159 t17612 t17511)
(.stop 159 t17612 t17510))
(.left false 968750000000000000000000000
(.stop 319 t17582 t17381)
(.stop 191 t17584 t17381))))
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.right false 300125000000000000000000000
(.stop 191 t17588 t17379)
(.stop 255 t17588 t17381))
(.right false 300125000000000000000000000
(.stop 159 t17589 t17379)
(.stop 191 t17589 t17381)))
(.right false 300125000000000000000000000
(.left true 767670898437500000000000000
(.stop 191 t17595 t17379)
(.stop 159 t17596 t17379))
(.left true 767670898437500000000000000
(.stop 255 t17595 t17381)
(.stop 191 t17596 t17381)))))))))))
(.left false 875000000000000000000000000
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t17473 t17269)
(.right false 428750000000000000000000000
(.stop 127 t17480 t17423)
(.stop 127 t17480 t17424)))
(.left true 524433593750000000000000000
(.stop 127 t17476 t17269)
(.right false 428750000000000000000000000
(.left true 568334960937500000000000000
(.stop 95 t17508 t17423)
(.stop 127 t17509 t17423))
(.left true 568334960937500000000000000
(.stop 127 t17508 t17424)
(.stop 127 t17509 t17424)))))
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.right false 428750000000000000000000000
(.stop 127 t17473 t17346)
(.stop 127 t17473 t17347))
(.right false 428750000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t17474 t17346)
(.stop 127 t17475 t17346))
(.left true 568334960937500000000000000
(.stop 127 t17474 t17347)
(.stop 127 t17475 t17347))))
(.left true 524433593750000000000000000
(.right false 428750000000000000000000000
(.stop 127 t17476 t17346)
(.stop 127 t17476 t17347))
(.right false 428750000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t17508 t17346)
(.stop 159 t17509 t17346))
(.left true 568334960937500000000000000
(.stop 127 t17508 t17347)
(.stop 159 t17509 t17347))))))
(.right false 428750000000000000000000000
(.left true 524433593750000000000000000
(.left false 812500000000000000000000000
(.stop 159 t17473 t17123)
(.stop 191 t17476 t17123))
(.left false 812500000000000000000000000
(.right true 131250000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t17474 t17420)
(.stop 159 t17475 t17420))
(.left true 568334960937500000000000000
(.stop 159 t17474 t17419)
(.stop 255 t17475 t17419)))
(.right true 131250000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t17508 t17420)
(.stop 191 t17509 t17420))
(.left true 568334960937500000000000000
(.stop 159 t17508 t17419)
(.stop 255 t17509 t17419)))))
(.left true 524433593750000000000000000
(.left false 812500000000000000000000000
(.right true 131250000000000000000000000
(.stop 127 t17473 t17422)
(.stop 159 t17473 t17421))
(.right true 131250000000000000000000000
(.stop 127 t17476 t17422)
(.stop 159 t17476 t17421)))
(.left false 812500000000000000000000000
(.right true 131250000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t17474 t17422)
(.stop 191 t17475 t17422))
(.left true 568334960937500000000000000
(.stop 159 t17474 t17421)
(.stop 255 t17475 t17421)))
(.right true 131250000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t17508 t17422)
(.stop 191 t17509 t17422))
(.left true 568334960937500000000000000
(.stop 159 t17508 t17421)
(.stop 255 t17509 t17421)))))))
(.right true 105000000000000000000000000
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.right false 428750000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t17487 t17423)
(.stop 127 t17488 t17423))
(.left true 663256835937500000000000000
(.stop 127 t17487 t17424)
(.stop 127 t17488 t17424)))
(.right false 428750000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t17487 t17346)
(.left false 781250000000000000000000000
(.stop 127 t17489 t17346)
(.stop 127 t17490 t17346)))
(.left true 663256835937500000000000000
(.stop 159 t17487 t17347)
(.left false 781250000000000000000000000
(.stop 127 t17489 t17347)
(.stop 127 t17490 t17347)))))
(.right true 61250000000000000000000000
(.left true 767670898437500000000000000
(.right false 428750000000000000000000000
(.stop 127 t17514 t17423)
(.stop 127 t17514 t17424))
(.left false 781250000000000000000000000
(.stop 95 t17495 t17269)
(.stop 95 t17496 t17269)))
(.right false 428750000000000000000000000
(.left true 767670898437500000000000000
(.left false 781250000000000000000000000
(.stop 127 t17493 t17346)
(.stop 127 t17494 t17346))
(.stop 127 t17515 t17346))
(.left true 767670898437500000000000000
(.left false 781250000000000000000000000
(.stop 127 t17493 t17347)
(.stop 127 t17494 t17347))
(.stop 159 t17515 t17347)))))
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.right false 428750000000000000000000000
(.left true 663256835937500000000000000
(.left false 843750000000000000000000000
(.stop 127 t17497 t17423)
(.stop 127 t17499 t17423))
(.left false 843750000000000000000000000
(.stop 127 t17498 t17423)
(.stop 127 t17500 t17423)))
(.left true 663256835937500000000000000
(.left false 843750000000000000000000000
(.stop 127 t17497 t17424)
(.stop 127 t17499 t17424))
(.left false 843750000000000000000000000
(.stop 127 t17498 t17424)
(.stop 159 t17500 t17424))))
(.right false 428750000000000000000000000
(.left true 663256835937500000000000000
(.left false 843750000000000000000000000
(.stop 127 t17497 t17346)
(.stop 159 t17499 t17346))
(.left false 843750000000000000000000000
(.stop 159 t17498 t17346)
(.stop 159 t17500 t17346)))
(.left true 663256835937500000000000000
(.left false 843750000000000000000000000
(.stop 159 t17497 t17347)
(.stop 159 t17499 t17347))
(.left false 843750000000000000000000000
(.stop 159 t17498 t17347)
(.stop 159 t17500 t17347)))))
(.right true 61250000000000000000000000
(.right false 428750000000000000000000000
(.left false 843750000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t17502 t17423)
(.stop 95 t17503 t17423))
(.left true 767670898437500000000000000
(.stop 127 t17504 t17423)
(.stop 127 t17505 t17423)))
(.left false 843750000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t17502 t17424)
(.stop 95 t17503 t17424))
(.left true 767670898437500000000000000
(.stop 127 t17504 t17424)
(.stop 127 t17505 t17424))))
(.right false 428750000000000000000000000
(.left true 767670898437500000000000000
(.left false 843750000000000000000000000
(.stop 127 t17502 t17346)
(.stop 159 t17504 t17346))
(.left false 843750000000000000000000000
(.stop 127 t17503 t17346)
(.stop 127 t17505 t17346)))
(.left true 767670898437500000000000000
(.left false 843750000000000000000000000
(.stop 127 t17502 t17347)
(.stop 159 t17504 t17347))
(.left false 843750000000000000000000000
(.stop 127 t17503 t17347)
(.stop 127 t17505 t17347)))))))
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right false 428750000000000000000000000
(.left true 663256835937500000000000000
(.right true 131250000000000000000000000
(.left false 781250000000000000000000000
(.stop 159 t17512 t17420)
(.stop 159 t17513 t17420))
(.left false 781250000000000000000000000
(.stop 191 t17512 t17419)
(.stop 191 t17513 t17419)))
(.left false 781250000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t17489 t17420)
(.stop 191 t17489 t17419))
(.right true 131250000000000000000000000
(.stop 159 t17490 t17420)
(.stop 191 t17490 t17419))))
(.right true 131250000000000000000000000
(.left true 663256835937500000000000000
(.left false 781250000000000000000000000
(.stop 191 t17512 t17422)
(.stop 191 t17513 t17422))
(.left false 781250000000000000000000000
(.stop 191 t17489 t17422)
(.stop 191 t17490 t17422)))
(.left true 663256835937500000000000000
(.left false 781250000000000000000000000
(.stop 255 t17512 t17421)
(.stop 255 t17513 t17421))
(.left false 781250000000000000000000000
(.stop 191 t17489 t17421)
(.stop 255 t17490 t17421)))))
(.right false 428750000000000000000000000
(.left true 767670898437500000000000000
(.left false 781250000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t17493 t17420)
(.stop 159 t17493 t17419))
(.right true 131250000000000000000000000
(.stop 159 t17494 t17420)
(.stop 191 t17494 t17419)))
(.left false 781250000000000000000000000
(.stop 127 t17495 t17123)
(.stop 159 t17496 t17123)))
(.left true 767670898437500000000000000
(.right true 131250000000000000000000000
(.left false 781250000000000000000000000
(.stop 159 t17493 t17422)
(.stop 159 t17494 t17422))
(.left false 781250000000000000000000000
(.stop 191 t17493 t17421)
(.stop 191 t17494 t17421)))
(.left false 781250000000000000000000000
(.stop 159 t17495 t17124)
(.stop 191 t17496 t17124)))))
(.left true 714277343750000000000000000
(.right false 428750000000000000000000000
(.right true 131250000000000000000000000
(.left true 663256835937500000000000000
(.left false 843750000000000000000000000
(.stop 191 t17497 t17420)
(.stop 191 t17499 t17420))
(.left false 843750000000000000000000000
(.stop 191 t17498 t17420)
(.stop 255 t17500 t17420)))
(.left true 663256835937500000000000000
(.left false 843750000000000000000000000
(.stop 191 t17497 t17419)
(.stop 191 t17499 t17419))
(.left false 843750000000000000000000000
(.stop 255 t17498 t17419)
(.stop 255 t17500 t17419))))
(.right true 131250000000000000000000000
(.left true 663256835937500000000000000
(.left false 843750000000000000000000000
(.stop 191 t17497 t17422)
(.stop 191 t17499 t17422))
(.left false 843750000000000000000000000
(.stop 191 t17498 t17422)
(.stop 255 t17500 t17422)))
(.left true 663256835937500000000000000
(.left false 843750000000000000000000000
(.stop 255 t17497 t17421)
(.stop 191 t17499 t17421))
(.left false 843750000000000000000000000
(.stop 255 t17498 t17421)
(.stop 255 t17500 t17421)))))
(.right false 428750000000000000000000000
(.left true 767670898437500000000000000
(.left false 843750000000000000000000000
(.right true 131250000000000000000000000
(.stop 191 t17502 t17420)
(.stop 191 t17502 t17419))
(.right true 131250000000000000000000000
(.stop 191 t17504 t17420)
(.stop 255 t17504 t17419)))
(.left false 843750000000000000000000000
(.stop 255 t17503 t17123)
(.right true 131250000000000000000000000
(.stop 159 t17505 t17420)
(.stop 191 t17505 t17419))))
(.left true 767670898437500000000000000
(.right true 131250000000000000000000000
(.left false 843750000000000000000000000
(.stop 191 t17502 t17422)
(.stop 191 t17504 t17422))
(.left false 843750000000000000000000000
(.stop 255 t17502 t17421)
(.stop 255 t17504 t17421)))
(.left false 843750000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t17503 t17422)
(.stop 191 t17503 t17421))
(.right true 131250000000000000000000000
(.stop 159 t17505 t17422)
(.stop 191 t17505 t17421)))))))))
(.left true 614609375000000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t17473 t17277)
(.right true 32812500000000000000000000
(.stop 127 t17480 t17618)
(.stop 191 t17480 t17617)))
(.left true 524433593750000000000000000
(.stop 127 t17476 t17277)
(.right true 32812500000000000000000000
(.left true 568334960937500000000000000
(.stop 95 t17508 t17618)
(.stop 127 t17509 t17618))
(.right false 600250000000000000000000000
(.stop 127 t17477 t17619)
(.stop 127 t17477 t17620)))))
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.stop 159 t17473 t17276)
(.right false 600250000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t17474 t17407)
(.stop 127 t17475 t17407))
(.left true 568334960937500000000000000
(.stop 127 t17474 t17408)
(.stop 127 t17475 t17408))))
(.left true 524433593750000000000000000
(.stop 159 t17476 t17276)
(.right false 600250000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t17508 t17407)
(.stop 159 t17509 t17407))
(.left true 568334960937500000000000000
(.stop 127 t17508 t17408)
(.stop 159 t17509 t17408))))))
(.left true 524433593750000000000000000
(.right true 131250000000000000000000000
(.left false 812500000000000000000000000
(.right false 600250000000000000000000000
(.stop 159 t17473 t17402)
(.stop 159 t17473 t17404))
(.stop 255 t17476 t17130))
(.left false 812500000000000000000000000
(.right false 600250000000000000000000000
(.stop 159 t17473 t17401)
(.stop 191 t17473 t17403))
(.right false 600250000000000000000000000
(.stop 159 t17476 t17401)
(.stop 159 t17476 t17403))))
(.left false 812500000000000000000000000
(.right true 131250000000000000000000000
(.right false 600250000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t17474 t17402)
(.stop 191 t17475 t17402))
(.left true 568334960937500000000000000
(.stop 159 t17474 t17404)
(.stop 255 t17475 t17404)))
(.right false 600250000000000000000000000
(.left true 568334960937500000000000000
(.stop 191 t17474 t17401)
(.stop 255 t17475 t17401))
(.left true 568334960937500000000000000
(.stop 191 t17474 t17403)
(.stop 319 t17475 t17403))))
(.right true 131250000000000000000000000
(.right false 600250000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t17508 t17402)
(.stop 191 t17509 t17402))
(.left true 568334960937500000000000000
(.stop 159 t17508 t17404)
(.stop 191 t17509 t17404)))
(.right false 600250000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t17508 t17401)
(.stop 255 t17509 t17401))
(.left true 568334960937500000000000000
(.stop 159 t17508 t17403)
(.stop 255 t17509 t17403)))))))
(.right true 105000000000000000000000000
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.left true 663256835937500000000000000
(.left false 781250000000000000000000000
(.stop 127 t17512 t17277)
(.stop 127 t17513 t17277))
(.left false 781250000000000000000000000
(.stop 127 t17489 t17277)
(.stop 127 t17490 t17277)))
(.right false 600250000000000000000000000
(.left true 663256835937500000000000000
(.stop 191 t17487 t17407)
(.left false 781250000000000000000000000
(.stop 127 t17489 t17407)
(.stop 127 t17490 t17407)))
(.left true 663256835937500000000000000
(.stop 191 t17487 t17408)
(.left false 781250000000000000000000000
(.stop 127 t17489 t17408)
(.stop 159 t17490 t17408)))))
(.right true 61250000000000000000000000
(.left true 767670898437500000000000000
(.left false 781250000000000000000000000
(.stop 127 t17493 t17277)
(.stop 127 t17494 t17277))
(.stop 159 t17515 t17277))
(.right false 600250000000000000000000000
(.left true 767670898437500000000000000
(.left false 781250000000000000000000000
(.stop 127 t17493 t17407)
(.stop 127 t17494 t17407))
(.stop 159 t17515 t17407))
(.left true 767670898437500000000000000
(.left false 781250000000000000000000000
(.stop 127 t17493 t17408)
(.stop 127 t17494 t17408))
(.stop 159 t17515 t17408)))))
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.left true 663256835937500000000000000
(.left false 843750000000000000000000000
(.right false 600250000000000000000000000
(.stop 127 t17497 t17621)
(.stop 127 t17497 t17622))
(.right true 32812500000000000000000000
(.stop 127 t17499 t17618)
(.stop 127 t17499 t17617)))
(.left false 843750000000000000000000000
(.right false 600250000000000000000000000
(.stop 127 t17498 t17621)
(.stop 127 t17498 t17622))
(.right false 600250000000000000000000000
(.stop 159 t17500 t17621)
(.right true 32812500000000000000000000
(.stop 127 t17500 t17623)
(.stop 127 t17500 t17620)))))
(.right false 600250000000000000000000000
(.left true 663256835937500000000000000
(.left false 843750000000000000000000000
(.stop 159 t17497 t17407)
(.stop 159 t17499 t17407))
(.left false 843750000000000000000000000
(.stop 159 t17498 t17407)
(.stop 159 t17500 t17407)))
(.left true 663256835937500000000000000
(.left false 843750000000000000000000000
(.stop 159 t17497 t17408)
(.stop 159 t17499 t17408))
(.left false 843750000000000000000000000
(.stop 159 t17498 t17408)
(.stop 159 t17500 t17408)))))
(.right true 61250000000000000000000000
(.left false 843750000000000000000000000
(.left true 767670898437500000000000000
(.right false 600250000000000000000000000
(.stop 127 t17502 t17621)
(.stop 127 t17502 t17622))
(.stop 127 t17503 t17277))
(.left true 767670898437500000000000000
(.right false 600250000000000000000000000
(.stop 159 t17504 t17621)
(.stop 159 t17504 t17622))
(.right false 600250000000000000000000000
(.stop 127 t17505 t17621)
(.stop 127 t17505 t17622))))
(.right false 600250000000000000000000000
(.left true 767670898437500000000000000
(.left false 843750000000000000000000000
(.stop 159 t17502 t17407)
(.stop 159 t17504 t17407))
(.left false 843750000000000000000000000
(.stop 127 t17503 t17407)
(.stop 127 t17505 t17407)))
(.left true 767670898437500000000000000
(.left false 843750000000000000000000000
(.stop 159 t17502 t17408)
(.stop 159 t17504 t17408))
(.left false 843750000000000000000000000
(.stop 127 t17503 t17408)
(.stop 127 t17505 t17408)))))))
(.left true 714277343750000000000000000
(.left false 812500000000000000000000000
(.right false 600250000000000000000000000
(.right true 131250000000000000000000000
(.left true 663256835937500000000000000
(.left false 781250000000000000000000000
(.stop 191 t17512 t17402)
(.stop 191 t17513 t17402))
(.left false 781250000000000000000000000
(.stop 191 t17489 t17402)
(.stop 191 t17490 t17402)))
(.left true 663256835937500000000000000
(.left false 781250000000000000000000000
(.stop 255 t17512 t17401)
(.stop 255 t17513 t17401))
(.left false 781250000000000000000000000
(.stop 255 t17489 t17401)
(.stop 255 t17490 t17401))))
(.right true 131250000000000000000000000
(.left true 663256835937500000000000000
(.left false 781250000000000000000000000
(.stop 191 t17512 t17404)
(.stop 191 t17513 t17404))
(.left false 781250000000000000000000000
(.stop 255 t17489 t17404)
(.stop 255 t17490 t17404)))
(.left true 663256835937500000000000000
(.left false 781250000000000000000000000
(.stop 255 t17512 t17403)
(.stop 255 t17513 t17403))
(.left false 781250000000000000000000000
(.stop 319 t17489 t17403)
(.stop 319 t17490 t17403)))))
(.right true 131250000000000000000000000
(.right false 600250000000000000000000000
(.left true 663256835937500000000000000
(.left false 843750000000000000000000000
(.stop 191 t17497 t17402)
(.stop 191 t17499 t17402))
(.left false 843750000000000000000000000
(.stop 191 t17498 t17402)
(.stop 255 t17500 t17402)))
(.left true 663256835937500000000000000
(.left false 843750000000000000000000000
(.stop 191 t17497 t17404)
(.stop 191 t17499 t17404))
(.left false 843750000000000000000000000
(.stop 255 t17498 t17404)
(.stop 255 t17500 t17404))))
(.right false 600250000000000000000000000
(.left true 663256835937500000000000000
(.left false 843750000000000000000000000
(.stop 255 t17497 t17401)
(.stop 255 t17499 t17401))
(.left false 843750000000000000000000000
(.stop 255 t17498 t17401)
(.stop 255 t17500 t17401)))
(.left true 663256835937500000000000000
(.left false 843750000000000000000000000
(.stop 255 t17497 t17403)
(.stop 255 t17499 t17403))
(.left false 843750000000000000000000000
(.stop 319 t17498 t17403)
(.stop 255 t17500 t17403))))))
(.left false 812500000000000000000000000
(.right false 600250000000000000000000000
(.left true 767670898437500000000000000
(.right true 131250000000000000000000000
(.left false 781250000000000000000000000
(.stop 191 t17493 t17402)
(.stop 191 t17494 t17402))
(.left false 781250000000000000000000000
(.stop 255 t17493 t17401)
(.stop 255 t17494 t17401)))
(.left false 781250000000000000000000000
(.stop 319 t17495 t17302)
(.right true 131250000000000000000000000
(.stop 159 t17496 t17402)
(.stop 191 t17496 t17401))))
(.left true 767670898437500000000000000
(.right true 131250000000000000000000000
(.left false 781250000000000000000000000
(.stop 191 t17493 t17404)
(.stop 191 t17494 t17404))
(.left false 781250000000000000000000000
(.stop 255 t17493 t17403)
(.stop 255 t17494 t17403)))
(.right true 131250000000000000000000000
(.left false 781250000000000000000000000
(.stop 159 t17495 t17404)
(.stop 159 t17496 t17404))
(.left false 781250000000000000000000000
(.stop 191 t17495 t17403)
(.stop 191 t17496 t17403)))))
(.right false 600250000000000000000000000
(.right true 131250000000000000000000000
(.left true 767670898437500000000000000
(.left false 843750000000000000000000000
(.stop 191 t17502 t17402)
(.stop 191 t17504 t17402))
(.left false 843750000000000000000000000
(.stop 159 t17503 t17402)
(.stop 159 t17505 t17402)))
(.left true 767670898437500000000000000
(.left false 843750000000000000000000000
(.stop 255 t17502 t17401)
(.stop 255 t17504 t17401))
(.left false 843750000000000000000000000
(.stop 191 t17503 t17401)
(.stop 191 t17505 t17401))))
(.right true 131250000000000000000000000
(.left true 767670898437500000000000000
(.left false 843750000000000000000000000
(.stop 191 t17502 t17404)
(.stop 191 t17504 t17404))
(.left false 843750000000000000000000000
(.stop 159 t17503 t17404)
(.stop 159 t17505 t17404)))
(.left true 767670898437500000000000000
(.left false 843750000000000000000000000
(.stop 255 t17502 t17403)
(.stop 255 t17504 t17403))
(.left false 843750000000000000000000000
(.stop 191 t17503 t17403)
(.stop 191 t17505 t17403))))))))))
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t17517 t17269)
(.right false 428750000000000000000000000
(.left false 906250000000000000000000000
(.stop 159 t17519 t17423)
(.stop 191 t17520 t17423))
(.left false 906250000000000000000000000
(.left true 568334960937500000000000000
(.stop 95 t17624 t17424)
(.stop 127 t17625 t17424))
(.left true 568334960937500000000000000
(.stop 95 t17626 t17424)
(.stop 127 t17627 t17424)))))
(.left true 524433593750000000000000000
(.stop 127 t17521 t17269)
(.right false 428750000000000000000000000
(.left false 968750000000000000000000000
(.left true 568334960937500000000000000
(.stop 95 t17628 t17423)
(.stop 127 t17629 t17423))
(.left true 568334960937500000000000000
(.stop 95 t17630 t17423)
(.stop 127 t17631 t17423)))
(.left false 968750000000000000000000000
(.right true 32812500000000000000000000
(.stop 127 t17522 t17633)
(.stop 127 t17522 t17632))
(.right true 32812500000000000000000000
(.stop 127 t17523 t17633)
(.stop 127 t17523 t17632))))))
(.left false 937500000000000000000000000
(.right false 428750000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t17517 t17346)
(.left true 568334960937500000000000000
(.stop 127 t17597 t17346)
(.stop 159 t17598 t17346)))
(.left true 524433593750000000000000000
(.stop 127 t17517 t17347)
(.left true 568334960937500000000000000
(.stop 127 t17597 t17347)
(.stop 159 t17598 t17347))))
(.right false 428750000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t17521 t17346)
(.left false 968750000000000000000000000
(.stop 159 t17522 t17346)
(.stop 127 t17523 t17346)))
(.left true 524433593750000000000000000
(.stop 127 t17521 t17347)
(.stop 255 t17524 t17347)))))
(.right false 428750000000000000000000000
(.left true 524433593750000000000000000
(.left false 937500000000000000000000000
(.stop 159 t17517 t17123)
(.stop 159 t17521 t17123))
(.left false 937500000000000000000000000
(.right true 131250000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t17597 t17420)
(.stop 191 t17598 t17420))
(.left true 568334960937500000000000000
(.stop 127 t17597 t17419)
(.stop 191 t17598 t17419)))
(.right true 131250000000000000000000000
(.stop 255 t17524 t17420)
(.stop 191 t17524 t17419))))
(.left true 524433593750000000000000000
(.left false 937500000000000000000000000
(.right true 131250000000000000000000000
(.stop 127 t17517 t17422)
(.stop 127 t17517 t17421))
(.stop 159 t17521 t17124))
(.left false 937500000000000000000000000
(.right true 131250000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t17597 t17422)
(.stop 191 t17598 t17422))
(.stop 319 t17518 t17421))
(.right true 131250000000000000000000000
(.stop 191 t17524 t17422)
(.stop 191 t17524 t17421))))))
(.right true 105000000000000000000000000
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.right false 428750000000000000000000000
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.right true 32812500000000000000000000
(.stop 127 t17525 t17639)
(.stop 127 t17525 t17638))
(.right true 32812500000000000000000000
(.stop 127 t17526 t17639)
(.stop 127 t17526 t17638)))
(.left true 663256835937500000000000000
(.right true 32812500000000000000000000
(.stop 127 t17527 t17639)
(.stop 127 t17527 t17638))
(.right true 32812500000000000000000000
(.left true 688470458984375000000000000
(.stop 127 t17528 t17639)
(.stop 127 t17529 t17639))
(.stop 127 t17541 t17638))))
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.right true 32812500000000000000000000
(.stop 127 t17525 t17633)
(.stop 127 t17525 t17632))
(.right true 32812500000000000000000000
(.stop 127 t17526 t17633)
(.stop 127 t17526 t17632)))
(.left true 663256835937500000000000000
(.right true 32812500000000000000000000
(.stop 127 t17527 t17633)
(.stop 127 t17527 t17632))
(.right true 32812500000000000000000000
(.left true 688470458984375000000000000
(.stop 127 t17528 t17633)
(.stop 127 t17529 t17633))
(.stop 127 t17541 t17632)))))
(.right false 428750000000000000000000000
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t17525 t17346)
(.right true 85312500000000000000000000
(.stop 127 t17526 t17635)
(.stop 159 t17526 t17634)))
(.left true 663256835937500000000000000
(.stop 159 t17527 t17346)
(.right true 85312500000000000000000000
(.stop 127 t17541 t17635)
(.stop 159 t17541 t17634))))
(.left true 663256835937500000000000000
(.left false 906250000000000000000000000
(.stop 159 t17525 t17347)
(.stop 159 t17527 t17347))
(.left false 906250000000000000000000000
(.stop 191 t17526 t17347)
(.right true 85312500000000000000000000
(.stop 127 t17541 t17637)
(.stop 159 t17541 t17636))))))
(.right true 61250000000000000000000000
(.left false 906250000000000000000000000
(.right false 428750000000000000000000000
(.left true 767670898437500000000000000
(.right true 32812500000000000000000000
(.stop 127 t17532 t17639)
(.stop 127 t17532 t17638))
(.stop 127 t17533 t17423))
(.left true 767670898437500000000000000
(.right true 32812500000000000000000000
(.stop 127 t17532 t17633)
(.stop 127 t17532 t17632))
(.stop 159 t17533 t17424)))
(.right false 428750000000000000000000000
(.left true 767670898437500000000000000
(.right true 32812500000000000000000000
(.left true 740677490234375000000000000
(.stop 127 t17534 t17639)
(.stop 127 t17535 t17639))
(.stop 127 t17546 t17638))
(.right true 32812500000000000000000000
(.stop 127 t17538 t17639)
(.stop 127 t17538 t17638)))
(.left true 767670898437500000000000000
(.right true 32812500000000000000000000
(.left true 740677490234375000000000000
(.stop 127 t17534 t17633)
(.stop 127 t17535 t17633))
(.stop 127 t17546 t17632))
(.right true 32812500000000000000000000
(.stop 127 t17538 t17633)
(.stop 127 t17538 t17632)))))
(.right false 428750000000000000000000000
(.left false 906250000000000000000000000
(.left true 767670898437500000000000000
(.right true 85312500000000000000000000
(.stop 127 t17532 t17635)
(.stop 127 t17532 t17634))
(.stop 159 t17533 t17346))
(.left true 767670898437500000000000000
(.right true 85312500000000000000000000
(.stop 127 t17546 t17635)
(.stop 159 t17546 t17634))
(.stop 191 t17538 t17346)))
(.left false 906250000000000000000000000
(.left true 767670898437500000000000000
(.stop 191 t17532 t17347)
(.stop 159 t17533 t17347))
(.left true 767670898437500000000000000
(.stop 191 t17546 t17347)
(.stop 159 t17538 t17347))))))
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.right false 428750000000000000000000000
(.left false 968750000000000000000000000
(.left true 663256835937500000000000000
(.right true 32812500000000000000000000
(.stop 127 t17549 t17639)
(.stop 127 t17549 t17638))
(.right true 32812500000000000000000000
(.left true 688470458984375000000000000
(.stop 127 t17585 t17639)
(.left false 953125000000000000000000000
(.stop 127 t17554 t17639)
(.stop 127 t17552 t17639)))
(.stop 159 t17582 t17638)))
(.left true 663256835937500000000000000
(.right true 32812500000000000000000000
(.stop 127 t17557 t17639)
(.stop 127 t17557 t17638))
(.right true 32812500000000000000000000
(.left false 984375000000000000000000000
(.left true 688470458984375000000000000
(.stop 127 t17558 t17639)
(.stop 127 t17559 t17639))
(.left true 688470458984375000000000000
(.stop 127 t17560 t17639)
(.stop 127 t17561 t17639)))
(.stop 159 t17584 t17638))))
(.left false 968750000000000000000000000
(.left true 663256835937500000000000000
(.right true 32812500000000000000000000
(.stop 127 t17549 t17633)
(.stop 127 t17549 t17632))
(.right true 32812500000000000000000000
(.left true 688470458984375000000000000
(.stop 127 t17585 t17633)
(.left false 953125000000000000000000000
(.stop 127 t17554 t17633)
(.stop 127 t17552 t17633)))
(.stop 127 t17582 t17632)))
(.left true 663256835937500000000000000
(.right true 32812500000000000000000000
(.stop 127 t17557 t17633)
(.stop 127 t17557 t17632))
(.right true 32812500000000000000000000
(.left false 984375000000000000000000000
(.left true 688470458984375000000000000
(.stop 127 t17558 t17633)
(.stop 127 t17559 t17633))
(.left true 688470458984375000000000000
(.stop 127 t17560 t17633)
(.stop 127 t17561 t17633)))
(.stop 127 t17584 t17632)))))
(.right false 428750000000000000000000000
(.left false 968750000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t17549 t17346)
(.right true 85312500000000000000000000
(.stop 127 t17582 t17635)
(.stop 159 t17582 t17634)))
(.left true 663256835937500000000000000
(.stop 159 t17557 t17346)
(.right true 85312500000000000000000000
(.stop 127 t17584 t17635)
(.stop 127 t17584 t17634))))
(.left false 968750000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t17549 t17347)
(.right true 85312500000000000000000000
(.stop 127 t17582 t17637)
(.stop 127 t17582 t17636)))
(.left true 663256835937500000000000000
(.stop 159 t17557 t17347)
(.stop 191 t17584 t17347)))))
(.right true 61250000000000000000000000
(.left false 968750000000000000000000000
(.right false 428750000000000000000000000
(.left true 767670898437500000000000000
(.right true 32812500000000000000000000
(.left false 953125000000000000000000000
(.stop 159 t17563 t17639)
(.left true 740677490234375000000000000
(.stop 127 t17564 t17639)
(.stop 127 t17565 t17639)))
(.stop 159 t17588 t17638))
(.right true 32812500000000000000000000
(.left false 953125000000000000000000000
(.stop 127 t17568 t17639)
(.stop 127 t17569 t17639))
(.stop 159 t17589 t17638)))
(.left true 767670898437500000000000000
(.right true 32812500000000000000000000
(.left true 740677490234375000000000000
(.left false 953125000000000000000000000
(.stop 127 t17566 t17633)
(.stop 127 t17564 t17633))
(.left false 953125000000000000000000000
(.stop 127 t17567 t17633)
(.stop 127 t17565 t17633)))
(.stop 127 t17588 t17632))
(.right true 32812500000000000000000000
(.left false 953125000000000000000000000
(.stop 127 t17568 t17633)
(.stop 159 t17569 t17633))
(.stop 127 t17589 t17632))))
(.right false 428750000000000000000000000
(.left true 767670898437500000000000000
(.right true 32812500000000000000000000
(.left false 984375000000000000000000000
(.left true 740677490234375000000000000
(.stop 127 t17572 t17639)
(.stop 127 t17573 t17639))
(.left true 740677490234375000000000000
(.stop 159 t17574 t17639)
(.stop 159 t17575 t17639)))
(.stop 159 t17595 t17638))
(.right true 32812500000000000000000000
(.left false 984375000000000000000000000
(.left true 795257568359375000000000000
(.stop 127 t17578 t17639)
(.stop 127 t17579 t17639))
(.left true 795257568359375000000000000
(.stop 127 t17580 t17639)
(.stop 127 t17581 t17639)))
(.stop 159 t17596 t17638)))
(.left true 767670898437500000000000000
(.right true 32812500000000000000000000
(.left false 984375000000000000000000000
(.left true 740677490234375000000000000
(.stop 159 t17572 t17633)
(.stop 127 t17573 t17633))
(.left true 740677490234375000000000000
(.stop 159 t17574 t17633)
(.stop 159 t17575 t17633)))
(.stop 127 t17595 t17632))
(.right true 32812500000000000000000000
(.left false 984375000000000000000000000
(.left true 795257568359375000000000000
(.stop 127 t17578 t17633)
(.stop 127 t17579 t17633))
(.left true 795257568359375000000000000
(.stop 127 t17580 t17633)
(.stop 127 t17581 t17633)))
(.stop 127 t17596 t17632)))))
(.right false 428750000000000000000000000
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.right true 85312500000000000000000000
(.stop 127 t17588 t17635)
(.stop 159 t17588 t17634))
(.right true 85312500000000000000000000
(.stop 127 t17589 t17635)
(.stop 127 t17589 t17634)))
(.left true 767670898437500000000000000
(.right true 85312500000000000000000000
(.stop 127 t17595 t17635)
(.stop 159 t17595 t17634))
(.right true 85312500000000000000000000
(.stop 127 t17596 t17635)
(.stop 127 t17596 t17634))))
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.stop 255 t17588 t17347)
(.stop 191 t17589 t17347))
(.left true 767670898437500000000000000
(.right true 85312500000000000000000000
(.stop 127 t17595 t17637)
(.stop 127 t17595 t17636))
(.stop 191 t17596 t17347)))))))
(.left false 937500000000000000000000000
(.right false 428750000000000000000000000
(.left true 714277343750000000000000000
(.right true 131250000000000000000000000
(.left true 663256835937500000000000000
(.left false 906250000000000000000000000
(.stop 191 t17525 t17420)
(.stop 191 t17527 t17420))
(.left false 906250000000000000000000000
(.stop 255 t17526 t17420)
(.stop 255 t17541 t17420)))
(.left true 663256835937500000000000000
(.left false 906250000000000000000000000
(.stop 191 t17525 t17419)
(.stop 191 t17527 t17419))
(.left false 906250000000000000000000000
(.stop 255 t17526 t17419)
(.stop 255 t17541 t17419))))
(.left true 767670898437500000000000000
(.right true 131250000000000000000000000
(.left false 906250000000000000000000000
(.stop 255 t17532 t17420)
(.stop 255 t17546 t17420))
(.left false 906250000000000000000000000
(.stop 255 t17532 t17419)
(.stop 255 t17546 t17419)))
(.left false 906250000000000000000000000
(.right true 131250000000000000000000000
(.stop 191 t17533 t17420)
(.stop 191 t17533 t17419))
(.right true 131250000000000000000000000
(.stop 191 t17538 t17420)
(.stop 191 t17538 t17419)))))
(.left true 714277343750000000000000000
(.right true 131250000000000000000000000
(.left true 663256835937500000000000000
(.left false 906250000000000000000000000
(.stop 191 t17525 t17422)
(.stop 159 t17527 t17422))
(.left false 906250000000000000000000000
(.stop 255 t17526 t17422)
(.stop 255 t17541 t17422)))
(.left true 663256835937500000000000000
(.stop 359 t17607 t17421)
(.left false 906250000000000000000000000
(.stop 255 t17526 t17421)
(.stop 255 t17541 t17421))))
(.right true 131250000000000000000000000
(.left true 767670898437500000000000000
(.left false 906250000000000000000000000
(.stop 191 t17532 t17422)
(.stop 191 t17546 t17422))
(.left false 906250000000000000000000000
(.stop 191 t17533 t17422)
(.stop 191 t17538 t17422)))
(.left true 767670898437500000000000000
(.left false 906250000000000000000000000
(.stop 255 t17532 t17421)
(.stop 255 t17546 t17421))
(.left false 906250000000000000000000000
(.stop 191 t17533 t17421)
(.stop 191 t17538 t17421))))))
(.right false 428750000000000000000000000
(.left true 714277343750000000000000000
(.right true 131250000000000000000000000
(.left true 663256835937500000000000000
(.left false 968750000000000000000000000
(.stop 159 t17549 t17420)
(.stop 159 t17557 t17420))
(.left false 968750000000000000000000000
(.stop 255 t17582 t17420)
(.stop 191 t17584 t17420)))
(.left true 663256835937500000000000000
(.stop 255 t17612 t17419)
(.left false 968750000000000000000000000
(.stop 255 t17582 t17419)
(.stop 191 t17584 t17419))))
(.right true 131250000000000000000000000
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.stop 255 t17588 t17420)
(.stop 191 t17589 t17420))
(.left true 767670898437500000000000000
(.stop 255 t17595 t17420)
(.stop 191 t17596 t17420)))
(.left true 767670898437500000000000000
(.left false 968750000000000000000000000
(.stop 255 t17588 t17419)
(.stop 191 t17595 t17419))
(.left false 968750000000000000000000000
(.stop 191 t17589 t17419)
(.stop 191 t17596 t17419)))))
(.left true 714277343750000000000000000
(.right true 131250000000000000000000000
(.left true 663256835937500000000000000
(.stop 255 t17612 t17422)
(.left false 968750000000000000000000000
(.stop 191 t17582 t17422)
(.stop 191 t17584 t17422)))
(.left true 663256835937500000000000000
(.stop 255 t17612 t17421)
(.left false 968750000000000000000000000
(.stop 191 t17582 t17421)
(.stop 191 t17584 t17421))))
(.right true 131250000000000000000000000
(.left true 767670898437500000000000000
(.left false 968750000000000000000000000
(.stop 191 t17588 t17422)
(.stop 191 t17595 t17422))
(.left false 968750000000000000000000000
(.stop 191 t17589 t17422)
(.stop 191 t17596 t17422)))
(.left true 767670898437500000000000000
(.left false 968750000000000000000000000
(.stop 255 t17588 t17421)
(.stop 191 t17595 t17421))
(.left false 968750000000000000000000000
(.stop 191 t17589 t17421)
(.stop 191 t17596 t17421)))))))))
(.left true 614609375000000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t17517 t17277)
(.right true 32812500000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t17519 t17618)
(.stop 127 t17520 t17618))
(.right false 600250000000000000000000000
(.stop 127 t17518 t17619)
(.stop 127 t17518 t17620))))
(.left true 524433593750000000000000000
(.stop 127 t17521 t17277)
(.right true 32812500000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t17522 t17618)
(.stop 127 t17523 t17618))
(.left false 968750000000000000000000000
(.stop 127 t17522 t17617)
(.stop 127 t17523 t17617)))))
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.stop 159 t17517 t17276)
(.right false 600250000000000000000000000
(.right true 85312500000000000000000000
(.stop 127 t17518 t17641)
(.stop 159 t17518 t17640))
(.right true 85312500000000000000000000
(.stop 127 t17518 t17643)
(.stop 159 t17518 t17642))))
(.left true 524433593750000000000000000
(.stop 127 t17521 t17276)
(.right false 600250000000000000000000000
(.stop 191 t17524 t17407)
(.stop 191 t17524 t17408)))))
(.left true 524433593750000000000000000
(.right true 131250000000000000000000000
(.left false 937500000000000000000000000
(.stop 191 t17517 t17130)
(.stop 159 t17521 t17130))
(.left false 937500000000000000000000000
(.stop 255 t17517 t17129)
(.stop 159 t17521 t17129)))
(.left false 937500000000000000000000000
(.right true 131250000000000000000000000
(.right false 600250000000000000000000000
(.stop 319 t17518 t17402)
(.stop 319 t17518 t17404))
(.right false 600250000000000000000000000
(.stop 319 t17518 t17401)
(.stop 319 t17518 t17403)))
(.right true 131250000000000000000000000
(.right false 600250000000000000000000000
(.stop 191 t17524 t17402)
(.stop 191 t17524 t17404))
(.right false 600250000000000000000000000
(.stop 191 t17524 t17401)
(.stop 255 t17524 t17403))))))
(.right true 105000000000000000000000000
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.right true 32812500000000000000000000
(.stop 127 t17525 t17618)
(.stop 159 t17525 t17617))
(.right false 600250000000000000000000000
(.right true 32812500000000000000000000
(.stop 127 t17526 t17645)
(.stop 127 t17526 t17619))
(.right true 32812500000000000000000000
(.stop 127 t17526 t17623)
(.stop 127 t17526 t17620))))
(.left true 663256835937500000000000000
(.right true 32812500000000000000000000
(.right false 600250000000000000000000000
(.stop 127 t17527 t17645)
(.stop 127 t17527 t17623))
(.stop 159 t17527 t17617))
(.right true 32812500000000000000000000
(.right false 600250000000000000000000000
(.left true 688470458984375000000000000
(.stop 127 t17528 t17645)
(.stop 127 t17529 t17645))
(.left true 688470458984375000000000000
(.stop 127 t17528 t17623)
(.stop 127 t17529 t17623)))
(.right false 600250000000000000000000000
(.stop 127 t17541 t17619)
(.stop 127 t17541 t17620)))))
(.right false 600250000000000000000000000
(.left true 663256835937500000000000000
(.left false 906250000000000000000000000
(.stop 159 t17525 t17407)
(.stop 159 t17527 t17407))
(.left false 906250000000000000000000000
(.stop 191 t17526 t17407)
(.stop 191 t17541 t17407)))
(.left true 663256835937500000000000000
(.left false 906250000000000000000000000
(.stop 159 t17525 t17408)
(.stop 159 t17527 t17408))
(.left false 906250000000000000000000000
(.stop 159 t17526 t17408)
(.stop 191 t17541 t17408)))))
(.right true 61250000000000000000000000
(.left false 906250000000000000000000000
(.left true 767670898437500000000000000
(.right false 600250000000000000000000000
(.right true 32812500000000000000000000
(.stop 127 t17532 t17645)
(.stop 127 t17532 t17619))
(.right true 32812500000000000000000000
(.stop 127 t17532 t17623)
(.stop 127 t17532 t17620)))
(.right false 600250000000000000000000000
(.stop 159 t17533 t17621)
(.right true 32812500000000000000000000
(.stop 127 t17533 t17623)
(.stop 127 t17533 t17620))))
(.left true 767670898437500000000000000
(.right false 600250000000000000000000000
(.right true 32812500000000000000000000
(.left true 740677490234375000000000000
(.stop 127 t17534 t17645)
(.stop 127 t17535 t17645))
(.stop 127 t17546 t17619))
(.right true 32812500000000000000000000
(.left true 740677490234375000000000000
(.stop 127 t17534 t17623)
(.stop 127 t17535 t17623))
(.stop 127 t17546 t17620)))
(.right false 600250000000000000000000000
(.right true 32812500000000000000000000
(.stop 127 t17538 t17645)
(.stop 127 t17538 t17619))
(.right true 32812500000000000000000000
(.stop 127 t17538 t17623)
(.stop 127 t17538 t17620)))))
(.right false 600250000000000000000000000
(.left false 906250000000000000000000000
(.left true 767670898437500000000000000
(.stop 159 t17532 t17407)
(.stop 159 t17533 t17407))
(.left true 767670898437500000000000000
(.stop 191 t17546 t17407)
(.stop 159 t17538 t17407)))
(.left true 767670898437500000000000000
(.left false 906250000000000000000000000
(.stop 159 t17532 t17408)
(.stop 159 t17546 t17408))
(.left false 906250000000000000000000000
(.stop 159 t17533 t17408)
(.stop 159 t17538 t17408))))))
(.right true 61250000000000000000000000
(.left true 714277343750000000000000000
(.left false 968750000000000000000000000
(.left true 663256835937500000000000000
(.right true 32812500000000000000000000
(.right false 600250000000000000000000000
(.stop 127 t17549 t17645)
(.stop 127 t17549 t17623))
(.stop 159 t17549 t17617))
(.right true 32812500000000000000000000
(.right false 600250000000000000000000000
(.left true 688470458984375000000000000
(.stop 127 t17585 t17645)
(.left false 953125000000000000000000000
(.stop 127 t17554 t17645)
(.stop 127 t17552 t17645)))
(.left true 688470458984375000000000000
(.stop 127 t17585 t17623)
(.left false 953125000000000000000000000
(.stop 127 t17554 t17623)
(.stop 127 t17552 t17623))))
(.right false 600250000000000000000000000
(.stop 127 t17582 t17619)
(.stop 127 t17582 t17620))))
(.right true 32812500000000000000000000
(.left true 663256835937500000000000000
(.right false 600250000000000000000000000
(.stop 127 t17557 t17645)
(.stop 127 t17557 t17623))
(.right false 600250000000000000000000000
(.left false 984375000000000000000000000
(.left true 688470458984375000000000000
(.stop 127 t17558 t17645)
(.stop 127 t17559 t17645))
(.left true 688470458984375000000000000
(.stop 127 t17560 t17645)
(.stop 127 t17561 t17645)))
(.left false 984375000000000000000000000
(.left true 688470458984375000000000000
(.stop 127 t17558 t17623)
(.stop 127 t17559 t17623))
(.left true 688470458984375000000000000
(.stop 127 t17560 t17623)
(.stop 127 t17561 t17623)))))
(.left true 663256835937500000000000000
(.stop 127 t17557 t17617)
(.right false 600250000000000000000000000
(.stop 127 t17584 t17619)
(.stop 127 t17584 t17620)))))
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.right true 32812500000000000000000000
(.right false 600250000000000000000000000
(.left true 740677490234375000000000000
(.left false 953125000000000000000000000
(.stop 127 t17566 t17645)
(.stop 127 t17564 t17645))
(.left false 953125000000000000000000000
(.stop 127 t17567 t17645)
(.stop 127 t17565 t17645)))
(.left true 740677490234375000000000000
(.left false 953125000000000000000000000
(.stop 127 t17566 t17623)
(.stop 127 t17564 t17623))
(.left false 953125000000000000000000000
(.stop 127 t17567 t17623)
(.stop 127 t17565 t17623))))
(.right false 600250000000000000000000000
(.stop 127 t17588 t17619)
(.stop 127 t17588 t17620)))
(.right false 600250000000000000000000000
(.right true 32812500000000000000000000
(.left false 953125000000000000000000000
(.stop 127 t17568 t17645)
(.stop 159 t17569 t17645))
(.stop 127 t17589 t17619))
(.right true 32812500000000000000000000
(.left false 953125000000000000000000000
(.stop 127 t17568 t17623)
(.stop 159 t17569 t17623))
(.stop 127 t17589 t17620))))
(.left true 767670898437500000000000000
(.right true 32812500000000000000000000
(.right false 600250000000000000000000000
(.left false 984375000000000000000000000
(.left true 740677490234375000000000000
(.stop 159 t17572 t17645)
(.stop 159 t17573 t17645))
(.left true 740677490234375000000000000
(.right true 16953125000000000000000000
(.stop 127 t17574 t17647)
(.stop 127 t17574 t17646))
(.stop 159 t17575 t17645)))
(.left false 984375000000000000000000000
(.left true 740677490234375000000000000
(.stop 159 t17572 t17623)
(.stop 159 t17573 t17623))
(.left true 740677490234375000000000000
(.right true 16953125000000000000000000
(.stop 127 t17574 t17649)
(.stop 127 t17574 t17648))
(.right true 16953125000000000000000000
(.stop 127 t17575 t17649)
(.stop 127 t17575 t17648)))))
(.right false 600250000000000000000000000
(.stop 127 t17595 t17619)
(.stop 127 t17595 t17620)))
(.right false 600250000000000000000000000
(.right true 32812500000000000000000000
(.left false 984375000000000000000000000
(.left true 795257568359375000000000000
(.stop 127 t17578 t17645)
(.stop 127 t17579 t17645))
(.left true 795257568359375000000000000
(.stop 127 t17580 t17645)
(.stop 127 t17581 t17645)))
(.stop 127 t17596 t17619))
(.right true 32812500000000000000000000
(.left false 984375000000000000000000000
(.left true 795257568359375000000000000
(.stop 127 t17578 t17623)
(.stop 127 t17579 t17623))
(.left true 795257568359375000000000000
(.stop 127 t17580 t17623)
(.stop 127 t17581 t17623)))
(.stop 127 t17596 t17620))))))
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.left false 968750000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t17549 t17407)
(.stop 191 t17582 t17407))
(.left true 663256835937500000000000000
(.stop 159 t17557 t17407)
(.stop 159 t17584 t17407)))
(.left false 968750000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t17549 t17408)
(.stop 191 t17582 t17408))
(.left true 663256835937500000000000000
(.stop 159 t17557 t17408)
(.stop 159 t17584 t17408))))
(.right false 600250000000000000000000000
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.stop 191 t17588 t17407)
(.stop 159 t17589 t17407))
(.left true 767670898437500000000000000
(.stop 191 t17595 t17407)
(.stop 159 t17596 t17407)))
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.stop 159 t17588 t17408)
(.stop 159 t17589 t17408))
(.left true 767670898437500000000000000
(.stop 159 t17595 t17408)
(.stop 159 t17596 t17408)))))))
(.left true 714277343750000000000000000
(.left false 937500000000000000000000000
(.right true 131250000000000000000000000
(.right false 600250000000000000000000000
(.left true 663256835937500000000000000
(.left false 906250000000000000000000000
(.stop 191 t17525 t17402)
(.stop 159 t17527 t17402))
(.left false 906250000000000000000000000
(.stop 255 t17526 t17402)
(.stop 191 t17541 t17402)))
(.left true 663256835937500000000000000
(.stop 319 t17607 t17404)
(.left false 906250000000000000000000000
(.stop 255 t17526 t17404)
(.stop 191 t17541 t17404))))
(.right false 600250000000000000000000000
(.left true 663256835937500000000000000
(.stop 319 t17607 t17401)
(.left false 906250000000000000000000000
(.stop 255 t17526 t17401)
(.stop 255 t17541 t17401)))
(.left true 663256835937500000000000000
(.stop 319 t17607 t17403)
(.left false 906250000000000000000000000
(.stop 255 t17526 t17403)
(.stop 255 t17541 t17403)))))
(.right true 131250000000000000000000000
(.right false 600250000000000000000000000
(.left true 663256835937500000000000000
(.stop 191 t17612 t17402)
(.left false 968750000000000000000000000
(.stop 191 t17582 t17402)
(.stop 191 t17584 t17402)))
(.left true 663256835937500000000000000
(.stop 191 t17612 t17404)
(.left false 968750000000000000000000000
(.stop 191 t17582 t17404)
(.stop 159 t17584 t17404))))
(.right false 600250000000000000000000000
(.left true 663256835937500000000000000
(.stop 255 t17612 t17401)
(.stop 359 t17644 t17401))
(.left true 663256835937500000000000000
(.stop 255 t17612 t17403)
(.stop 319 t17644 t17403)))))
(.left false 937500000000000000000000000
(.right true 131250000000000000000000000
(.right false 600250000000000000000000000
(.left true 767670898437500000000000000
(.left false 906250000000000000000000000
(.stop 191 t17532 t17402)
(.stop 191 t17546 t17402))
(.left false 906250000000000000000000000
(.stop 191 t17533 t17402)
(.stop 191 t17538 t17402)))
(.left true 767670898437500000000000000
(.left false 906250000000000000000000000
(.stop 191 t17532 t17404)
(.stop 191 t17546 t17404))
(.left false 906250000000000000000000000
(.stop 191 t17533 t17404)
(.stop 191 t17538 t17404))))
(.right false 600250000000000000000000000
(.left true 767670898437500000000000000
(.left false 906250000000000000000000000
(.stop 255 t17532 t17401)
(.stop 255 t17546 t17401))
(.left false 906250000000000000000000000
(.stop 191 t17533 t17401)
(.stop 191 t17538 t17401)))
(.left true 767670898437500000000000000
(.left false 906250000000000000000000000
(.stop 255 t17532 t17403)
(.stop 255 t17546 t17403))
(.left false 906250000000000000000000000
(.stop 191 t17533 t17403)
(.stop 191 t17538 t17403)))))
(.right true 131250000000000000000000000
(.right false 600250000000000000000000000
(.left true 767670898437500000000000000
(.left false 968750000000000000000000000
(.stop 191 t17588 t17402)
(.stop 191 t17595 t17402))
(.left false 968750000000000000000000000
(.stop 191 t17589 t17402)
(.stop 159 t17596 t17402)))
(.left true 767670898437500000000000000
(.left false 968750000000000000000000000
(.stop 191 t17588 t17404)
(.stop 191 t17595 t17404))
(.left false 968750000000000000000000000
(.stop 191 t17589 t17404)
(.stop 159 t17596 t17404))))
(.right false 600250000000000000000000000
(.left true 767670898437500000000000000
(.left false 968750000000000000000000000
(.stop 191 t17588 t17401)
(.stop 191 t17595 t17401))
(.left false 968750000000000000000000000
(.stop 191 t17589 t17401)
(.stop 191 t17596 t17401)))
(.left true 767670898437500000000000000
(.left false 968750000000000000000000000
(.stop 191 t17588 t17403)
(.stop 191 t17595 t17403))
(.left false 968750000000000000000000000
(.stop 191 t17589 t17403)
(.stop 191 t17596 t17403))))))))))))
(.left false 875000000000000000000000000
(.right false 343000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 812500000000000000000000000
(.left true 942089843750000000000000000
(.right false 85750000000000000000000000
(.stop 95 t17650 t17327)
(.stop 127 t17650 t17329))
(.stop 63 t17651 t17100))
(.left true 942089843750000000000000000
(.right false 85750000000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t17652 t17327)
(.stop 95 t17653 t17327))
(.left false 843750000000000000000000000
(.stop 95 t17652 t17329)
(.left true 881577148437500000000000000
(.stop 95 t17654 t17329)
(.stop 95 t17655 t17329))))
(.stop 95 t17656 t17100)))
(.left false 812500000000000000000000000
(.left true 942089843750000000000000000
(.right false 257250000000000000000000000
(.right true 105000000000000000000000000
(.stop 127 t17650 t17337)
(.stop 159 t17650 t17336))
(.right true 105000000000000000000000000
(.left false 781250000000000000000000000
(.stop 95 t17659 t17122)
(.stop 95 t17660 t17122))
(.left true 881577148437500000000000000
(.stop 127 t17657 t17121)
(.stop 95 t17658 t17121))))
(.right false 257250000000000000000000000
(.stop 63 t17651 t17105)
(.stop 63 t17651 t17106)))
(.right false 257250000000000000000000000
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t17652 t17337)
(.left true 881577148437500000000000000
(.stop 95 t17654 t17337)
(.stop 95 t17655 t17337)))
(.left false 843750000000000000000000000
(.stop 127 t17652 t17336)
(.left true 881577148437500000000000000
(.stop 95 t17654 t17336)
(.stop 95 t17655 t17336))))
(.stop 95 t17656 t17105))
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t17652 t17122)
(.left true 881577148437500000000000000
(.stop 127 t17654 t17122)
(.stop 95 t17655 t17122)))
(.left true 881577148437500000000000000
(.left false 843750000000000000000000000
(.stop 95 t17661 t17121)
(.stop 127 t17654 t17121))
(.stop 95 t17662 t17121)))
(.stop 95 t17656 t17106)))))
(.left false 812500000000000000000000000
(.right false 171500000000000000000000000
(.stop 47 t17663 t17100)
(.stop 63 t17663 t17101))
(.right false 171500000000000000000000000
(.stop 63 t17664 t17100)
(.stop 95 t17664 t17101))))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.left false 812500000000000000000000000
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t17650 t17269)
(.right false 428750000000000000000000000
(.stop 127 t17650 t17346)
(.stop 127 t17650 t17347)))
(.right false 428750000000000000000000000
(.left true 881577148437500000000000000
(.stop 127 t17657 t17123)
(.stop 95 t17658 t17123))
(.left true 881577148437500000000000000
(.stop 159 t17657 t17124)
(.stop 95 t17658 t17124))))
(.right true 105000000000000000000000000
(.stop 95 t17651 t17112)
(.stop 95 t17651 t17111)))
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t17652 t17269)
(.left true 881577148437500000000000000
(.stop 95 t17654 t17269)
(.stop 95 t17655 t17269)))
(.right false 428750000000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t17652 t17346)
(.stop 127 t17653 t17346))
(.left false 843750000000000000000000000
(.stop 127 t17652 t17347)
(.stop 127 t17653 t17347))))
(.right false 428750000000000000000000000
(.left true 881577148437500000000000000
(.left false 843750000000000000000000000
(.stop 127 t17661 t17123)
(.stop 127 t17654 t17123))
(.stop 127 t17662 t17123))
(.left true 881577148437500000000000000
(.left false 843750000000000000000000000
(.stop 127 t17661 t17124)
(.stop 159 t17654 t17124))
(.stop 127 t17662 t17124))))
(.right true 105000000000000000000000000
(.stop 127 t17656 t17112)
(.right false 428750000000000000000000000
(.stop 95 t17656 t17123)
(.stop 95 t17656 t17124)))))
(.left false 812500000000000000000000000
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t17650 t17277)
(.left true 881577148437500000000000000
(.stop 159 t17657 t17276)
(.stop 95 t17658 t17276)))
(.right false 600250000000000000000000000
(.left true 881577148437500000000000000
(.stop 191 t17657 t17302)
(.stop 95 t17658 t17302))
(.left true 881577148437500000000000000
(.left false 781250000000000000000000000
(.stop 127 t17665 t17303)
(.stop 159 t17666 t17303))
(.stop 127 t17658 t17303))))
(.right true 105000000000000000000000000
(.stop 95 t17651 t17114)
(.stop 95 t17651 t17113)))
(.right true 105000000000000000000000000
(.left true 942089843750000000000000000
(.right true 61250000000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t17652 t17277)
(.stop 127 t17653 t17277))
(.left true 881577148437500000000000000
(.right false 600250000000000000000000000
(.stop 127 t17667 t17407)
(.stop 127 t17667 t17408))
(.stop 127 t17662 t17276)))
(.stop 127 t17656 t17114))
(.left true 942089843750000000000000000
(.right false 600250000000000000000000000
(.left true 881577148437500000000000000
(.left false 843750000000000000000000000
(.stop 159 t17661 t17302)
(.stop 159 t17654 t17302))
(.stop 127 t17662 t17302))
(.left true 881577148437500000000000000
(.right true 131250000000000000000000000
(.stop 159 t17667 t17404)
(.stop 191 t17667 t17403))
(.stop 127 t17662 t17303)))
(.stop 159 t17656 t17113)))))
(.right false 514500000000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t17663 t17107)
(.left true 1207871093750000000000000000
(.stop 63 t17668 t17107)
(.stop 47 t17669 t17107)))
(.left false 812500000000000000000000000
(.stop 95 t17663 t17109)
(.left true 1207871093750000000000000000
(.stop 63 t17668 t17109)
(.stop 47 t17669 t17109))))))
(.right false 343000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 937500000000000000000000000
(.left true 942089843750000000000000000
(.right false 85750000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t17670 t17327)
(.left true 881577148437500000000000000
(.stop 95 t17671 t17327)
(.stop 95 t17672 t17327)))
(.left false 906250000000000000000000000
(.left true 881577148437500000000000000
(.stop 127 t17673 t17329)
(.stop 95 t17674 t17329))
(.left true 881577148437500000000000000
(.right false 128625000000000000000000000
(.stop 95 t17671 t17368)
(.stop 127 t17671 t17369))
(.stop 95 t17672 t17329))))
(.right false 85750000000000000000000000
(.stop 95 t17675 t17327)
(.stop 95 t17675 t17329)))
(.left true 942089843750000000000000000
(.right false 85750000000000000000000000
(.left false 968750000000000000000000000
(.left true 881577148437500000000000000
(.right false 42875000000000000000000000
(.stop 95 t17676 t17478)
(.stop 95 t17676 t17479))
(.stop 95 t17677 t17327))
(.left true 881577148437500000000000000
(.right false 42875000000000000000000000
(.stop 127 t17678 t17478)
(.stop 127 t17678 t17479))
(.stop 95 t17679 t17327)))
(.left false 968750000000000000000000000
(.left true 881577148437500000000000000
(.right false 128625000000000000000000000
(.stop 127 t17676 t17368)
(.right true 105000000000000000000000000
(.stop 127 t17676 t17485)
(.stop 95 t17676 t17482)))
(.stop 95 t17677 t17329))
(.left true 881577148437500000000000000
(.right true 105000000000000000000000000
(.right false 128625000000000000000000000
(.stop 127 t17678 t17483)
(.right true 61250000000000000000000000
(.stop 127 t17678 t17543)
(.stop 127 t17678 t17542)))
(.right false 128625000000000000000000000
(.stop 127 t17678 t17481)
(.stop 127 t17678 t17482)))
(.stop 191 t17679 t17329))))
(.right false 85750000000000000000000000
(.stop 95 t17680 t17327)
(.left false 968750000000000000000000000
(.stop 95 t17681 t17329)
(.stop 95 t17682 t17329)))))
(.left false 937500000000000000000000000
(.right false 257250000000000000000000000
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.left false 906250000000000000000000000
(.left true 881577148437500000000000000
(.stop 127 t17673 t17337)
(.stop 95 t17674 t17337))
(.left true 881577148437500000000000000
(.right true 61250000000000000000000000
(.stop 95 t17671 t17376)
(.stop 127 t17671 t17375))
(.stop 95 t17672 t17337)))
(.left false 906250000000000000000000000
(.left true 881577148437500000000000000
(.stop 127 t17673 t17336)
(.stop 95 t17674 t17336))
(.left true 881577148437500000000000000
(.right false 214375000000000000000000000
(.stop 95 t17671 t17373)
(.stop 127 t17671 t17374))
(.stop 95 t17672 t17336))))
(.right true 105000000000000000000000000
(.stop 95 t17675 t17337)
(.stop 95 t17675 t17336)))
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.left false 906250000000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t17670 t17384)
(.stop 159 t17670 t17383))
(.right true 61250000000000000000000000
(.left true 881577148437500000000000000
(.stop 127 t17671 t17384)
(.stop 95 t17672 t17384))
(.left true 881577148437500000000000000
(.stop 127 t17671 t17383)
(.stop 95 t17672 t17383))))
(.left false 906250000000000000000000000
(.left true 881577148437500000000000000
(.stop 159 t17673 t17121)
(.stop 95 t17674 t17121))
(.left true 881577148437500000000000000
(.stop 191 t17671 t17121)
(.stop 95 t17672 t17121))))
(.right true 105000000000000000000000000
(.stop 95 t17675 t17122)
(.stop 95 t17675 t17121))))
(.right false 257250000000000000000000000
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.left false 968750000000000000000000000
(.left true 881577148437500000000000000
(.right true 61250000000000000000000000
(.stop 127 t17676 t17376)
(.stop 159 t17676 t17375))
(.stop 127 t17677 t17337))
(.left true 881577148437500000000000000
(.right true 61250000000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t17683 t17376)
(.stop 127 t17684 t17376))
(.right false 214375000000000000000000000
(.stop 127 t17678 t17506)
(.stop 127 t17678 t17507)))
(.stop 127 t17679 t17337)))
(.left false 968750000000000000000000000
(.right false 214375000000000000000000000
(.left true 881577148437500000000000000
(.stop 127 t17676 t17373)
(.stop 95 t17677 t17373))
(.left true 881577148437500000000000000
(.stop 127 t17676 t17374)
(.stop 95 t17677 t17374)))
(.right false 214375000000000000000000000
(.left true 881577148437500000000000000
(.stop 127 t17678 t17373)
(.stop 95 t17679 t17373))
(.left true 881577148437500000000000000
(.stop 127 t17678 t17374)
(.stop 95 t17679 t17374)))))
(.right true 105000000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t17681 t17337)
(.stop 95 t17682 t17337))
(.stop 159 t17680 t17336)))
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.left false 968750000000000000000000000
(.right true 61250000000000000000000000
(.left true 881577148437500000000000000
(.stop 127 t17676 t17384)
(.stop 95 t17677 t17384))
(.left true 881577148437500000000000000
(.stop 127 t17676 t17383)
(.stop 95 t17677 t17383)))
(.right true 61250000000000000000000000
(.left true 881577148437500000000000000
(.right true 32812500000000000000000000
(.stop 127 t17678 t17611)
(.stop 127 t17678 t17610))
(.stop 95 t17679 t17384))
(.left true 881577148437500000000000000
(.stop 159 t17678 t17383)
(.stop 95 t17679 t17383))))
(.left false 968750000000000000000000000
(.left true 881577148437500000000000000
(.right false 300125000000000000000000000
(.stop 127 t17676 t17379)
(.stop 127 t17676 t17381))
(.stop 127 t17677 t17121))
(.left true 881577148437500000000000000
(.right false 300125000000000000000000000
(.stop 127 t17678 t17379)
(.stop 159 t17678 t17381))
(.stop 127 t17679 t17121))))
(.right true 105000000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t17681 t17122)
(.stop 127 t17682 t17122))
(.stop 159 t17680 t17121))))))
(.left false 937500000000000000000000000
(.right false 171500000000000000000000000
(.stop 95 t17685 t17100)
(.left true 1207871093750000000000000000
(.stop 63 t17686 t17101)
(.stop 47 t17687 t17101)))
(.right false 171500000000000000000000000
(.left true 1207871093750000000000000000
(.stop 63 t17688 t17100)
(.stop 47 t17689 t17100))
(.left true 1207871093750000000000000000
(.right false 257250000000000000000000000
(.stop 63 t17688 t17105)
(.stop 95 t17688 t17106))
(.stop 47 t17689 t17101)))))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.left false 937500000000000000000000000
(.right true 105000000000000000000000000
(.left true 942089843750000000000000000
(.right true 61250000000000000000000000
(.left false 906250000000000000000000000
(.left true 881577148437500000000000000
(.stop 127 t17673 t17269)
(.stop 95 t17674 t17269))
(.left true 881577148437500000000000000
(.right false 428750000000000000000000000
(.stop 127 t17671 t17423)
(.stop 127 t17671 t17424))
(.stop 95 t17672 t17269)))
(.right false 428750000000000000000000000
(.left false 906250000000000000000000000
(.stop 159 t17670 t17346)
(.left true 881577148437500000000000000
(.stop 127 t17671 t17346)
(.stop 95 t17672 t17346)))
(.left false 906250000000000000000000000
(.stop 159 t17670 t17347)
(.left true 881577148437500000000000000
(.stop 127 t17671 t17347)
(.stop 95 t17672 t17347)))))
(.right true 61250000000000000000000000
(.stop 95 t17675 t17269)
(.stop 127 t17675 t17268)))
(.left true 942089843750000000000000000
(.right false 428750000000000000000000000
(.left true 881577148437500000000000000
(.left false 906250000000000000000000000
(.stop 159 t17673 t17123)
(.stop 191 t17671 t17123))
(.stop 159 t17690 t17123))
(.left true 881577148437500000000000000
(.left false 906250000000000000000000000
(.stop 191 t17673 t17124)
(.stop 319 t17671 t17124))
(.stop 159 t17690 t17124)))
(.right false 428750000000000000000000000
(.stop 127 t17675 t17123)
(.stop 127 t17675 t17124))))
(.right true 105000000000000000000000000
(.left true 942089843750000000000000000
(.right true 61250000000000000000000000
(.left false 968750000000000000000000000
(.left true 881577148437500000000000000
(.right false 428750000000000000000000000
(.stop 127 t17676 t17423)
(.stop 159 t17676 t17424))
(.stop 127 t17677 t17269))
(.left true 881577148437500000000000000
(.right false 428750000000000000000000000
(.right true 32812500000000000000000000
(.stop 127 t17678 t17639)
(.stop 127 t17678 t17638))
(.right true 32812500000000000000000000
(.stop 127 t17678 t17633)
(.stop 127 t17678 t17632)))
(.stop 159 t17679 t17269)))
(.right false 428750000000000000000000000
(.left false 968750000000000000000000000
(.left true 881577148437500000000000000
(.stop 127 t17676 t17346)
(.stop 95 t17677 t17346))
(.left true 881577148437500000000000000
(.stop 127 t17678 t17346)
(.stop 127 t17679 t17346)))
(.left false 968750000000000000000000000
(.left true 881577148437500000000000000
(.stop 127 t17676 t17347)
(.stop 95 t17677 t17347))
(.left true 881577148437500000000000000
(.stop 127 t17678 t17347)
(.stop 127 t17679 t17347)))))
(.right true 61250000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t17681 t17269)
(.stop 95 t17682 t17269))
(.right false 428750000000000000000000000
(.stop 127 t17680 t17346)
(.stop 127 t17680 t17347))))
(.left true 942089843750000000000000000
(.right false 428750000000000000000000000
(.left false 968750000000000000000000000
(.left true 881577148437500000000000000
(.right true 131250000000000000000000000
(.stop 159 t17676 t17420)
(.stop 159 t17676 t17419))
(.stop 127 t17677 t17123))
(.left true 881577148437500000000000000
(.right true 131250000000000000000000000
(.stop 159 t17678 t17420)
(.stop 159 t17678 t17419))
(.stop 127 t17679 t17123)))
(.left true 881577148437500000000000000
(.right true 131250000000000000000000000
(.left false 968750000000000000000000000
(.stop 159 t17676 t17422)
(.stop 159 t17678 t17422))
(.left false 968750000000000000000000000
(.stop 159 t17676 t17421)
(.stop 159 t17678 t17421)))
(.left false 968750000000000000000000000
(.stop 127 t17677 t17124)
(.stop 127 t17679 t17124))))
(.right false 428750000000000000000000000
(.stop 159 t17680 t17123)
(.stop 159 t17680 t17124)))))
(.right true 105000000000000000000000000
(.left false 937500000000000000000000000
(.left true 942089843750000000000000000
(.right true 61250000000000000000000000
(.left false 906250000000000000000000000
(.left true 881577148437500000000000000
(.stop 127 t17673 t17277)
(.stop 95 t17674 t17277))
(.left true 881577148437500000000000000
(.right false 600250000000000000000000000
(.stop 127 t17671 t17621)
(.stop 127 t17671 t17622))
(.stop 95 t17672 t17277)))
(.left false 906250000000000000000000000
(.right false 600250000000000000000000000
(.stop 159 t17670 t17407)
(.stop 159 t17670 t17408))
(.right false 600250000000000000000000000
(.left true 881577148437500000000000000
(.stop 127 t17671 t17407)
(.stop 95 t17672 t17407))
(.stop 191 t17698 t17408))))
(.right true 61250000000000000000000000
(.stop 95 t17675 t17277)
(.stop 127 t17675 t17276)))
(.left true 942089843750000000000000000
(.right true 61250000000000000000000000
(.left false 968750000000000000000000000
(.left true 881577148437500000000000000
(.right false 600250000000000000000000000
(.stop 159 t17676 t17621)
(.right true 32812500000000000000000000
(.stop 127 t17676 t17623)
(.stop 127 t17676 t17620)))
(.stop 127 t17677 t17277))
(.left true 881577148437500000000000000
(.right false 600250000000000000000000000
(.right true 32812500000000000000000000
(.stop 127 t17678 t17645)
(.stop 127 t17678 t17619))
(.right true 32812500000000000000000000
(.stop 127 t17678 t17623)
(.stop 127 t17678 t17620)))
(.stop 127 t17679 t17277)))
(.left false 968750000000000000000000000
(.right false 600250000000000000000000000
(.left true 881577148437500000000000000
(.stop 127 t17676 t17407)
(.stop 95 t17677 t17407))
(.left true 881577148437500000000000000
(.stop 127 t17676 t17408)
(.stop 127 t17677 t17408)))
(.right false 600250000000000000000000000
(.left true 881577148437500000000000000
(.stop 127 t17678 t17407)
(.stop 127 t17679 t17407))
(.left true 881577148437500000000000000
(.stop 127 t17678 t17408)
(.stop 127 t17679 t17408)))))
(.right true 61250000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t17681 t17277)
(.stop 95 t17682 t17277))
(.left false 968750000000000000000000000
(.stop 127 t17681 t17276)
(.stop 127 t17682 t17276)))))
(.left false 937500000000000000000000000
(.left true 942089843750000000000000000
(.right false 600250000000000000000000000
(.left true 881577148437500000000000000
(.right true 131250000000000000000000000
(.stop 191 t17691 t17402)
(.stop 255 t17691 t17401))
(.stop 159 t17690 t17302))
(.right true 131250000000000000000000000
(.left true 881577148437500000000000000
(.stop 255 t17691 t17404)
(.stop 127 t17690 t17404))
(.left true 881577148437500000000000000
(.stop 255 t17691 t17403)
(.stop 159 t17690 t17403))))
(.right false 600250000000000000000000000
(.stop 127 t17675 t17302)
(.stop 127 t17675 t17303)))
(.left true 942089843750000000000000000
(.right false 600250000000000000000000000
(.right true 131250000000000000000000000
(.left false 968750000000000000000000000
(.stop 255 t17694 t17402)
(.stop 255 t17695 t17402))
(.left true 881577148437500000000000000
(.stop 319 t17692 t17401)
(.stop 159 t17693 t17401)))
(.right true 131250000000000000000000000
(.left false 968750000000000000000000000
(.stop 255 t17694 t17404)
(.stop 255 t17695 t17404))
(.left true 881577148437500000000000000
(.stop 255 t17692 t17403)
(.stop 159 t17693 t17403))))
(.right false 600250000000000000000000000
(.stop 159 t17680 t17302)
(.left true 1004975585937500000000000000
(.stop 127 t17696 t17303)
(.stop 95 t17697 t17303)))))))
(.right false 514500000000000000000000000
(.left false 937500000000000000000000000
(.left true 1207871093750000000000000000
(.stop 95 t17686 t17107)
(.stop 47 t17687 t17107))
(.left true 1207871093750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t17688 t17112)
(.stop 95 t17688 t17111))
(.stop 47 t17689 t17107)))
(.left false 937500000000000000000000000
(.left true 1207871093750000000000000000
(.stop 95 t17686 t17109)
(.stop 47 t17687 t17109))
(.left true 1207871093750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t17688 t17114)
(.stop 95 t17688 t17113))
(.stop 63 t17689 t17109))))))))))
(.left false 750000000000000000000000000
(.left true 2873750000000000000000000000
(.left true 2038437500000000000000000000
(.left false 625000000000000000000000000
(.right false 343000000000000000000000000
(.stop 47 t17699 t17241)
(.left true 1677734375000000000000000000
(.stop 31 t17700 t17253)
(.stop 23 t17701 t17253)))
(.right false 343000000000000000000000000
(.left true 1677734375000000000000000000
(.stop 31 t17702 t17241)
(.stop 23 t17703 t17241))
(.left true 1677734375000000000000000000
(.stop 47 t17702 t17253)
(.stop 23 t17703 t17253))))
(.left false 625000000000000000000000000
(.stop 23 t17704 t17315)
(.stop 23 t17705 t17315)))
(.left true 3860937500000000000000000000
(.left false 625000000000000000000000000
(.stop 15 t17706 t17315)
(.stop 15 t17707 t17315))
(.left false 625000000000000000000000000
(.stop 15 t17708 t17315)
(.stop 15 t17709 t17315))))
(.left true 2873750000000000000000000000
(.left true 2038437500000000000000000000
(.left false 875000000000000000000000000
(.right false 343000000000000000000000000
(.left true 1677734375000000000000000000
(.stop 47 t17710 t17241)
(.stop 31 t17711 t17241))
(.left true 1677734375000000000000000000
(.left false 812500000000000000000000000
(.stop 47 t17712 t17253)
(.stop 47 t17713 t17253))
(.stop 31 t17711 t17253)))
(.right false 343000000000000000000000000
(.left true 1677734375000000000000000000
(.left false 937500000000000000000000000
(.stop 47 t17714 t17241)
(.stop 47 t17715 t17241))
(.stop 31 t17716 t17241))
(.left true 1677734375000000000000000000
(.left false 937500000000000000000000000
(.stop 47 t17714 t17253)
(.right false 514500000000000000000000000
(.stop 47 t17715 t17107)
(.stop 47 t17715 t17109)))
(.stop 31 t17716 t17253))))
(.left false 875000000000000000000000000
(.left true 2437109375000000000000000000
(.stop 23 t17717 t17315)
(.stop 23 t17718 t17315))
(.left true 2437109375000000000000000000
(.stop 23 t17719 t17315)
(.stop 23 t17720 t17315))))
(.left false 875000000000000000000000000
(.left true 3860937500000000000000000000
(.stop 23 t17721 t17315)
(.stop 15 t17722 t17315))
(.left true 3860937500000000000000000000
(.left true 3348359375000000000000000000
(.stop 15 t17723 t17315)
(.stop 15 t17724 t17315))
(.left true 4411484375000000000000000000
(.stop 15 t17725 t17315)
(.stop 11 t17726 t17315))))))))

theorem tree01_ok : Route.test 92 359 61472008613607 tree01 x0 y1 = true := by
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
(.stop 63 t17228 t17131)
(.stop 95 t17228 t17132))
(.left true 310859375000000000000000000
(.stop 63 t17234 t17727)
(.stop 63 t17235 t17727)))
(.left true 215937500000000000000000000
(.right false 85750000000000000000000000
(.stop 95 t17230 t17131)
(.left false 187500000000000000000000000
(.stop 95 t17728 t17132)
(.stop 95 t17729 t17132)))
(.left true 310859375000000000000000000
(.right false 85750000000000000000000000
(.stop 63 t17232 t17131)
(.stop 95 t17232 t17132))
(.stop 127 t17233 t17727))))
(.left false 125000000000000000000000000
(.left true 215937500000000000000000000
(.right false 257250000000000000000000000
(.stop 159 t17228 t17133)
(.left false 62500000000000000000000000
(.stop 95 t17730 t17731)
(.right true 163750000000000000000000000
(.stop 63 t17732 t17137)
(.stop 95 t17732 t17138))))
(.right false 257250000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t17234 t17133)
(.stop 63 t17235 t17133))
(.left true 310859375000000000000000000
(.left false 62500000000000000000000000
(.stop 95 t17733 t17731)
(.stop 95 t17734 t17731))
(.stop 95 t17235 t17731))))
(.left true 215937500000000000000000000
(.right false 257250000000000000000000000
(.left false 187500000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17728 t17134)
(.stop 95 t17728 t17735))
(.right true 163750000000000000000000000
(.stop 63 t17729 t17134)
(.stop 127 t17729 t17735)))
(.left false 187500000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17728 t17137)
(.right false 300125000000000000000000000
(.stop 95 t17728 t17141)
(.stop 95 t17728 t17142)))
(.right true 163750000000000000000000000
(.stop 95 t17729 t17137)
(.right false 300125000000000000000000000
(.stop 127 t17729 t17141)
(.stop 159 t17729 t17142)))))
(.right false 257250000000000000000000000
(.left true 310859375000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t17236 t17133)
(.stop 159 t17237 t17133))
(.left false 187500000000000000000000000
(.stop 63 t17238 t17133)
(.stop 95 t17239 t17133)))
(.left true 310859375000000000000000000
(.left false 187500000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17236 t17137)
(.stop 95 t17236 t17138))
(.right true 163750000000000000000000000
(.stop 63 t17237 t17137)
(.left true 258652343750000000000000000
(.stop 95 t17736 t17138)
(.stop 95 t17737 t17138))))
(.left false 187500000000000000000000000
(.stop 95 t17238 t17731)
(.left true 372558593750000000000000000
(.stop 95 t17738 t17731)
(.stop 63 t17739 t17731))))))))
(.right false 514500000000000000000000000
(.left false 125000000000000000000000000
(.left true 215937500000000000000000000
(.right false 428750000000000000000000000
(.left false 62500000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17730 t17159)
(.stop 95 t17730 t17160))
(.right true 163750000000000000000000000
(.stop 63 t17732 t17159)
(.left true 158984375000000000000000000
(.stop 95 t17740 t17160)
(.stop 127 t17741 t17160))))
(.left false 62500000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17730 t17167)
(.stop 127 t17730 t17168))
(.right true 163750000000000000000000000
(.stop 63 t17732 t17167)
(.left true 158984375000000000000000000
(.stop 95 t17740 t17168)
(.stop 127 t17741 t17168)))))
(.left true 310859375000000000000000000
(.right false 428750000000000000000000000
(.left false 62500000000000000000000000
(.stop 95 t17733 t17166)
(.right true 163750000000000000000000000
(.stop 63 t17734 t17159)
(.stop 95 t17734 t17160)))
(.left false 62500000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17733 t17167)
(.stop 95 t17733 t17168))
(.left true 258652343750000000000000000
(.stop 127 t17742 t17162)
(.stop 95 t17743 t17162))))
(.right false 428750000000000000000000000
(.left false 62500000000000000000000000
(.stop 63 t17744 t17166)
(.stop 95 t17745 t17166))
(.left false 62500000000000000000000000
(.stop 95 t17744 t17162)
(.left true 372558593750000000000000000
(.stop 95 t17746 t17162)
(.stop 63 t17747 t17162))))))
(.left true 215937500000000000000000000
(.right false 428750000000000000000000000
(.left false 187500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17728 t17159)
(.left true 158984375000000000000000000
(.stop 127 t17748 t17160)
(.right false 385875000000000000000000000
(.stop 95 t17749 t17750)
(.stop 127 t17749 t17751))))
(.right true 163750000000000000000000000
(.stop 95 t17729 t17159)
(.left true 158984375000000000000000000
(.stop 127 t17752 t17160)
(.right true 193437500000000000000000000
(.stop 95 t17753 t17169)
(.stop 159 t17753 t17170)))))
(.left false 187500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17728 t17167)
(.left true 158984375000000000000000000
(.stop 127 t17748 t17168)
(.left false 156250000000000000000000000
(.stop 127 t17754 t17168)
(.stop 159 t17755 t17168))))
(.right true 163750000000000000000000000
(.stop 95 t17729 t17167)
(.left true 158984375000000000000000000
(.stop 159 t17752 t17168)
(.right true 193437500000000000000000000
(.stop 95 t17753 t17173)
(.stop 255 t17753 t17174))))))
(.left true 310859375000000000000000000
(.right false 428750000000000000000000000
(.left false 187500000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17236 t17159)
(.left true 258652343750000000000000000
(.stop 95 t17756 t17160)
(.stop 95 t17757 t17160)))
(.right true 163750000000000000000000000
(.stop 95 t17237 t17159)
(.left true 258652343750000000000000000
(.right false 385875000000000000000000000
(.stop 95 t17736 t17750)
(.stop 127 t17736 t17751))
(.stop 159 t17737 t17160))))
(.left false 187500000000000000000000000
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17756 t17167)
(.left false 156250000000000000000000000
(.stop 95 t17758 t17168)
(.stop 127 t17759 t17168)))
(.right true 163750000000000000000000000
(.stop 63 t17757 t17167)
(.stop 127 t17757 t17168)))
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17736 t17167)
(.left false 218750000000000000000000000
(.stop 127 t17760 t17168)
(.stop 191 t17761 t17168)))
(.right true 163750000000000000000000000
(.stop 63 t17737 t17167)
(.left false 218750000000000000000000000
(.stop 127 t17762 t17168)
(.right true 193437500000000000000000000
(.stop 95 t17763 t17173)
(.stop 127 t17763 t17174)))))))
(.left false 187500000000000000000000000
(.right false 428750000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t17764 t17166)
(.stop 63 t17765 t17166))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17764 t17167)
(.stop 95 t17764 t17168))
(.stop 95 t17765 t17162)))
(.right false 428750000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17738 t17159)
(.stop 127 t17738 t17160))
(.stop 95 t17739 t17166))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17738 t17167)
(.left false 218750000000000000000000000
(.stop 95 t17766 t17168)
(.stop 159 t17767 t17168)))
(.right true 163750000000000000000000000
(.stop 63 t17739 t17167)
(.stop 127 t17739 t17168))))))))
(.left false 125000000000000000000000000
(.left true 215937500000000000000000000
(.left false 62500000000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17730 t17183)
(.left true 158984375000000000000000000
(.stop 95 t17768 t17184)
(.stop 127 t17769 t17184)))
(.left true 158984375000000000000000000
(.stop 95 t17768 t17180)
(.stop 127 t17769 t17180)))
(.right false 600250000000000000000000000
(.left true 158984375000000000000000000
(.stop 127 t17740 t17179)
(.right true 163750000000000000000000000
(.stop 63 t17741 t17183)
(.stop 159 t17741 t17184)))
(.left true 158984375000000000000000000
(.stop 127 t17740 t17180)
(.right true 163750000000000000000000000
(.stop 63 t17741 t17190)
(.stop 159 t17741 t17192)))))
(.left true 310859375000000000000000000
(.left false 62500000000000000000000000
(.right false 600250000000000000000000000
(.left true 258652343750000000000000000
(.stop 95 t17770 t17179)
(.stop 95 t17771 t17179))
(.left true 258652343750000000000000000
(.stop 95 t17770 t17180)
(.stop 95 t17771 t17180)))
(.right false 600250000000000000000000000
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17742 t17183)
(.stop 127 t17742 t17184))
(.right true 163750000000000000000000000
(.stop 63 t17743 t17183)
(.stop 95 t17743 t17184)))
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17742 t17190)
(.stop 127 t17742 t17192))
(.right true 163750000000000000000000000
(.stop 63 t17743 t17190)
(.left false 93750000000000000000000000
(.stop 95 t17772 t17192)
(.stop 95 t17773 t17192))))))
(.left false 62500000000000000000000000
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t17774 t17179)
(.stop 63 t17775 t17179))
(.left true 372558593750000000000000000
(.stop 95 t17774 t17180)
(.stop 95 t17775 t17180)))
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t17746 t17179)
(.stop 95 t17747 t17179))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17746 t17190)
(.stop 127 t17746 t17192))
(.stop 95 t17747 t17180))))))
(.left true 215937500000000000000000000
(.left false 187500000000000000000000000
(.right false 600250000000000000000000000
(.left true 158984375000000000000000000
(.stop 159 t17748 t17179)
(.right true 163750000000000000000000000
(.stop 95 t17749 t17183)
(.left false 156250000000000000000000000
(.stop 127 t17754 t17184)
(.stop 159 t17755 t17184))))
(.left true 158984375000000000000000000
(.stop 127 t17748 t17180)
(.left false 156250000000000000000000000
(.stop 191 t17754 t17180)
(.right true 163750000000000000000000000
(.stop 95 t17755 t17190)
(.stop 127 t17755 t17192)))))
(.right false 600250000000000000000000000
(.left true 158984375000000000000000000
(.stop 191 t17752 t17179)
(.right true 163750000000000000000000000
(.stop 95 t17753 t17183)
(.left false 218750000000000000000000000
(.stop 191 t17776 t17184)
(.stop 255 t17777 t17184))))
(.left true 158984375000000000000000000
(.stop 159 t17752 t17180)
(.right true 163750000000000000000000000
(.stop 95 t17753 t17190)
(.left false 218750000000000000000000000
(.stop 159 t17776 t17192)
(.stop 159 t17777 t17192))))))
(.left true 310859375000000000000000000
(.left false 187500000000000000000000000
(.right false 600250000000000000000000000
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17756 t17183)
(.left false 156250000000000000000000000
(.stop 127 t17758 t17184)
(.stop 127 t17759 t17184)))
(.right true 163750000000000000000000000
(.stop 63 t17757 t17183)
(.left false 156250000000000000000000000
(.stop 95 t17778 t17184)
(.stop 159 t17779 t17184))))
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17756 t17190)
(.left false 156250000000000000000000000
(.stop 127 t17758 t17192)
(.stop 127 t17759 t17192)))
(.right true 163750000000000000000000000
(.stop 63 t17757 t17190)
(.left false 156250000000000000000000000
(.stop 127 t17778 t17192)
(.right true 193437500000000000000000000
(.stop 95 t17779 t17780)
(.stop 127 t17779 t17781))))))
(.right false 600250000000000000000000000
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17736 t17183)
(.left false 218750000000000000000000000
(.stop 159 t17760 t17184)
(.stop 159 t17761 t17184)))
(.right true 163750000000000000000000000
(.stop 63 t17737 t17183)
(.left false 218750000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17762 t17225)
(.stop 127 t17762 t17226))
(.right true 193437500000000000000000000
(.stop 95 t17763 t17225)
(.right false 557375000000000000000000000
(.stop 127 t17763 t17782)
(.stop 127 t17763 t17783))))))
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17736 t17190)
(.left false 218750000000000000000000000
(.stop 127 t17760 t17192)
(.stop 159 t17761 t17192)))
(.right true 163750000000000000000000000
(.stop 95 t17737 t17190)
(.left false 218750000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17762 t17780)
(.right false 643125000000000000000000000
(.stop 127 t17762 t17784)
(.stop 127 t17762 t17785)))
(.right true 193437500000000000000000000
(.stop 95 t17763 t17780)
(.right false 643125000000000000000000000
(.stop 127 t17763 t17784)
(.stop 127 t17763 t17785))))))))
(.left false 187500000000000000000000000
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17764 t17183)
(.left false 156250000000000000000000000
(.stop 95 t17786 t17184)
(.stop 127 t17787 t17184)))
(.right true 163750000000000000000000000
(.stop 63 t17765 t17183)
(.stop 95 t17765 t17184)))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17764 t17190)
(.left false 156250000000000000000000000
(.stop 127 t17786 t17192)
(.right true 193437500000000000000000000
(.stop 63 t17787 t17780)
(.stop 127 t17787 t17781))))
(.right true 163750000000000000000000000
(.stop 63 t17765 t17190)
(.left false 156250000000000000000000000
(.stop 95 t17788 t17192)
(.left true 406967773437500000000000000
(.stop 95 t17789 t17192)
(.stop 95 t17790 t17192))))))
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17738 t17183)
(.left false 218750000000000000000000000
(.right true 193437500000000000000000000
(.stop 63 t17766 t17225)
(.stop 127 t17766 t17226))
(.right true 193437500000000000000000000
(.stop 95 t17767 t17225)
(.stop 159 t17767 t17226))))
(.right true 163750000000000000000000000
(.stop 63 t17739 t17183)
(.left false 218750000000000000000000000
(.stop 95 t17791 t17184)
(.right true 193437500000000000000000000
(.stop 63 t17792 t17225)
(.stop 127 t17792 t17226)))))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17738 t17190)
(.left false 218750000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17766 t17780)
(.right false 643125000000000000000000000
(.stop 95 t17766 t17784)
(.stop 127 t17766 t17785)))
(.right true 193437500000000000000000000
(.stop 95 t17767 t17780)
(.left true 340522460937500000000000000
(.right false 643125000000000000000000000
(.stop 127 t17793 t17784)
(.stop 127 t17793 t17785))
(.right false 643125000000000000000000000
(.stop 127 t17794 t17784)
(.stop 127 t17794 t17785))))))
(.right true 163750000000000000000000000
(.stop 63 t17739 t17190)
(.left false 218750000000000000000000000
(.left true 406967773437500000000000000
(.right true 193437500000000000000000000
(.stop 63 t17795 t17780)
(.stop 95 t17795 t17781))
(.stop 95 t17796 t17192))
(.left true 406967773437500000000000000
(.right true 193437500000000000000000000
(.stop 63 t17797 t17780)
(.right false 643125000000000000000000000
(.stop 95 t17797 t17784)
(.stop 127 t17797 t17785)))
(.right true 193437500000000000000000000
(.stop 63 t17798 t17780)
(.stop 95 t17798 t17781)))))))))))))
(.right false 343000000000000000000000000
(.left true 823437500000000000000000000
(.left false 125000000000000000000000000
(.right false 171500000000000000000000000
(.stop 63 t17799 t17727)
(.left true 614609375000000000000000000
(.stop 63 t17240 t17800)
(.stop 47 t17242 t17800)))
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.stop 47 t17243 t17727)
(.stop 47 t17244 t17727))
(.left true 614609375000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t17245 t17800)
(.stop 95 t17246 t17800))
(.stop 47 t17244 t17800))))
(.left false 125000000000000000000000000
(.stop 47 t17249 t17801)
(.left true 1070234375000000000000000000
(.stop 47 t17250 t17801)
(.stop 31 t17251 t17801))))
(.left true 823437500000000000000000000
(.right false 514500000000000000000000000
(.left false 125000000000000000000000000
(.left true 614609375000000000000000000
(.right false 428750000000000000000000000
(.stop 63 t17240 t17166)
(.stop 63 t17240 t17162))
(.stop 47 t17242 t17802))
(.left true 614609375000000000000000000
(.left false 187500000000000000000000000
(.right false 428750000000000000000000000
(.stop 63 t17245 t17166)
(.stop 63 t17245 t17162))
(.right false 428750000000000000000000000
(.stop 95 t17246 t17166)
(.left true 524433593750000000000000000
(.stop 95 t17803 t17162)
(.stop 63 t17804 t17162))))
(.stop 63 t17244 t17802)))
(.left false 125000000000000000000000000
(.left true 614609375000000000000000000
(.left false 62500000000000000000000000
(.right false 600250000000000000000000000
(.stop 63 t17805 t17179)
(.stop 63 t17805 t17180))
(.right false 600250000000000000000000000
(.stop 63 t17806 t17179)
(.stop 95 t17806 t17180)))
(.stop 63 t17242 t17807))
(.left true 614609375000000000000000000
(.left false 187500000000000000000000000
(.right false 600250000000000000000000000
(.left true 524433593750000000000000000
(.stop 63 t17808 t17179)
(.stop 63 t17809 t17179))
(.left true 524433593750000000000000000
(.stop 95 t17808 t17180)
(.stop 63 t17809 t17180)))
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.stop 95 t17803 t17179)
(.left false 218750000000000000000000000
(.stop 95 t17810 t17180)
(.right true 163750000000000000000000000
(.stop 63 t17811 t17190)
(.stop 95 t17811 t17192))))
(.right false 600250000000000000000000000
(.stop 63 t17804 t17179)
(.stop 63 t17804 t17180))))
(.left false 187500000000000000000000000
(.stop 63 t17247 t17807)
(.stop 63 t17248 t17807)))))
(.left false 125000000000000000000000000
(.right false 514500000000000000000000000
(.stop 47 t17249 t17802)
(.left true 1070234375000000000000000000
(.stop 47 t17252 t17807)
(.stop 31 t17254 t17807)))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.stop 47 t17250 t17802)
(.stop 47 t17250 t17807))
(.stop 47 t17251 t17812))))))
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.left false 375000000000000000000000000
(.right false 171500000000000000000000000
(.left true 215937500000000000000000000
(.right false 85750000000000000000000000
(.stop 95 t17255 t17131)
(.right true 163750000000000000000000000
(.stop 63 t17255 t17143)
(.left false 312500000000000000000000000
(.stop 95 t17264 t17144)
(.stop 95 t17265 t17144))))
(.left true 310859375000000000000000000
(.right false 85750000000000000000000000
(.stop 95 t17256 t17131)
(.left false 312500000000000000000000000
(.stop 95 t17266 t17132)
(.stop 127 t17267 t17132)))
(.right false 85750000000000000000000000
(.stop 95 t17257 t17131)
(.left false 312500000000000000000000000
(.stop 63 t17258 t17132)
(.stop 95 t17259 t17132)))))
(.left true 215937500000000000000000000
(.right false 257250000000000000000000000
(.right false 214375000000000000000000000
(.left false 312500000000000000000000000
(.stop 127 t17264 t17152)
(.right true 163750000000000000000000000
(.stop 63 t17265 t17147)
(.stop 95 t17265 t17135)))
(.left false 312500000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17264 t17149)
(.stop 127 t17264 t17136))
(.right true 163750000000000000000000000
(.stop 95 t17265 t17149)
(.stop 127 t17265 t17136))))
(.left false 312500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17264 t17137)
(.right false 300125000000000000000000000
(.stop 159 t17264 t17141)
(.right true 193437500000000000000000000
(.stop 95 t17264 t17155)
(.stop 127 t17264 t17156))))
(.right true 163750000000000000000000000
(.stop 95 t17265 t17137)
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17265 t17205)
(.stop 127 t17265 t17206))
(.right true 193437500000000000000000000
(.stop 95 t17265 t17155)
(.stop 159 t17265 t17156))))))
(.right false 257250000000000000000000000
(.left true 310859375000000000000000000
(.left false 312500000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17266 t17134)
(.stop 127 t17266 t17735))
(.right true 163750000000000000000000000
(.stop 95 t17267 t17134)
(.right false 214375000000000000000000000
(.stop 95 t17267 t17135)
(.stop 127 t17267 t17136))))
(.left false 312500000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t17813 t17133)
(.stop 63 t17814 t17133))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17815 t17134)
(.stop 95 t17815 t17735))
(.stop 95 t17816 t17133))))
(.left true 310859375000000000000000000
(.left false 312500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17266 t17137)
(.right false 300125000000000000000000000
(.stop 127 t17266 t17141)
(.left true 258652343750000000000000000
(.stop 127 t17817 t17142)
(.stop 95 t17818 t17142))))
(.right true 163750000000000000000000000
(.stop 95 t17267 t17137)
(.right false 300125000000000000000000000
(.left true 258652343750000000000000000
(.stop 127 t17819 t17141)
(.stop 127 t17820 t17141))
(.left true 258652343750000000000000000
(.stop 159 t17819 t17142)
(.stop 127 t17820 t17142)))))
(.left false 312500000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17813 t17137)
(.stop 95 t17813 t17138))
(.stop 95 t17814 t17731))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17815 t17137)
(.right false 300125000000000000000000000
(.stop 95 t17815 t17141)
(.stop 127 t17815 t17142)))
(.right true 163750000000000000000000000
(.stop 63 t17816 t17137)
(.stop 95 t17816 t17138))))))))
(.right false 171500000000000000000000000
(.left true 215937500000000000000000000
(.right false 85750000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17260 t17194)
(.stop 95 t17260 t17195))
(.right true 163750000000000000000000000
(.stop 95 t17260 t17143)
(.right false 128625000000000000000000000
(.stop 95 t17260 t17145)
(.left false 437500000000000000000000000
(.stop 95 t17821 t17146)
(.stop 95 t17822 t17146)))))
(.right false 85750000000000000000000000
(.left true 310859375000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t17270 t17131)
(.stop 95 t17271 t17131))
(.left false 437500000000000000000000000
(.stop 95 t17262 t17131)
(.stop 95 t17263 t17131)))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17261 t17143)
(.left false 437500000000000000000000000
(.stop 127 t17270 t17144)
(.right false 128625000000000000000000000
(.stop 95 t17271 t17145)
(.stop 95 t17271 t17146))))
(.left false 437500000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17262 t17143)
(.stop 95 t17262 t17144))
(.right true 163750000000000000000000000
(.stop 95 t17263 t17143)
(.left true 372558593750000000000000000
(.stop 95 t17274 t17144)
(.stop 95 t17275 t17144)))))))
(.right false 257250000000000000000000000
(.left true 215937500000000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17260 t17147)
(.left false 437500000000000000000000000
(.stop 127 t17821 t17135)
(.stop 159 t17822 t17135)))
(.right true 163750000000000000000000000
(.stop 95 t17260 t17149)
(.left false 437500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17821 t17823)
(.stop 127 t17821 t17824))
(.right true 193437500000000000000000000
(.stop 95 t17822 t17823)
(.stop 127 t17822 t17824)))))
(.left true 310859375000000000000000000
(.right false 214375000000000000000000000
(.left false 437500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17270 t17147)
(.stop 127 t17270 t17135))
(.right true 163750000000000000000000000
(.stop 95 t17271 t17147)
(.right true 193437500000000000000000000
(.stop 95 t17271 t17825)
(.stop 95 t17271 t17826))))
(.left false 437500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17270 t17149)
(.right true 193437500000000000000000000
(.stop 95 t17270 t17823)
(.stop 127 t17270 t17824)))
(.right true 163750000000000000000000000
(.stop 95 t17271 t17149)
(.right true 193437500000000000000000000
(.stop 95 t17271 t17823)
(.stop 159 t17271 t17824)))))
(.left false 437500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17262 t17134)
(.left true 372558593750000000000000000
(.right false 214375000000000000000000000
(.stop 95 t17272 t17135)
(.stop 95 t17272 t17136))
(.stop 95 t17273 t17735)))
(.right true 163750000000000000000000000
(.stop 95 t17263 t17134)
(.right false 214375000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t17274 t17135)
(.stop 95 t17275 t17135))
(.left true 372558593750000000000000000
(.stop 127 t17274 t17136)
(.stop 127 t17275 t17136)))))))
(.left true 215937500000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17260 t17137)
(.right false 300125000000000000000000000
(.left false 437500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17821 t17205)
(.stop 127 t17821 t17206))
(.right true 193437500000000000000000000
(.stop 95 t17822 t17205)
(.stop 127 t17822 t17206)))
(.left false 437500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17821 t17155)
(.stop 159 t17821 t17156))
(.right true 193437500000000000000000000
(.stop 95 t17822 t17155)
(.stop 159 t17822 t17156)))))
(.left true 310859375000000000000000000
(.left false 437500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17270 t17137)
(.right false 300125000000000000000000000
(.left true 258652343750000000000000000
(.stop 159 t17827 t17141)
(.stop 159 t17828 t17141))
(.left true 258652343750000000000000000
(.stop 255 t17827 t17142)
(.right true 193437500000000000000000000
(.stop 95 t17828 t17155)
(.stop 127 t17828 t17156)))))
(.right true 163750000000000000000000000
(.stop 95 t17271 t17137)
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17271 t17205)
(.left true 258652343750000000000000000
(.stop 127 t17829 t17206)
(.stop 127 t17830 t17206)))
(.right true 193437500000000000000000000
(.stop 95 t17271 t17155)
(.left true 258652343750000000000000000
(.stop 127 t17829 t17156)
(.stop 159 t17830 t17156))))))
(.left false 437500000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17272 t17137)
(.right false 300125000000000000000000000
(.stop 127 t17272 t17141)
(.stop 255 t17272 t17142)))
(.right true 163750000000000000000000000
(.stop 95 t17273 t17137)
(.right false 300125000000000000000000000
(.stop 95 t17273 t17141)
(.stop 127 t17273 t17142))))
(.right true 163750000000000000000000000
(.stop 127 t17263 t17137)
(.left true 372558593750000000000000000
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17274 t17205)
(.stop 127 t17274 t17206))
(.right true 193437500000000000000000000
(.stop 95 t17274 t17155)
(.stop 127 t17274 t17156)))
(.right false 300125000000000000000000000
(.stop 159 t17275 t17141)
(.right true 193437500000000000000000000
(.stop 95 t17275 t17155)
(.stop 127 t17275 t17156)))))))))))
(.right false 514500000000000000000000000
(.left false 375000000000000000000000000
(.left true 215937500000000000000000000
(.right false 428750000000000000000000000
(.left false 312500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17264 t17159)
(.left true 158984375000000000000000000
(.stop 191 t17831 t17160)
(.right true 193437500000000000000000000
(.stop 95 t17832 t17169)
(.right false 385875000000000000000000000
(.stop 127 t17832 t17175)
(.stop 127 t17832 t17176)))))
(.right true 163750000000000000000000000
(.stop 95 t17265 t17159)
(.right true 193437500000000000000000000
(.stop 95 t17265 t17169)
(.right false 385875000000000000000000000
(.stop 159 t17265 t17175)
(.stop 255 t17265 t17176)))))
(.left false 312500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17264 t17167)
(.left true 158984375000000000000000000
(.stop 159 t17831 t17168)
(.right true 193437500000000000000000000
(.stop 95 t17832 t17173)
(.right false 471625000000000000000000000
(.stop 159 t17832 t17833)
(.stop 159 t17832 t17834)))))
(.right true 163750000000000000000000000
(.stop 95 t17265 t17167)
(.left true 158984375000000000000000000
(.stop 191 t17835 t17168)
(.right true 193437500000000000000000000
(.stop 95 t17836 t17173)
(.right false 471625000000000000000000000
(.stop 159 t17836 t17833)
(.stop 159 t17836 t17834)))))))
(.left true 310859375000000000000000000
(.right false 428750000000000000000000000
(.left false 312500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17266 t17159)
(.left true 258652343750000000000000000
(.right false 385875000000000000000000000
(.stop 127 t17817 t17750)
(.stop 159 t17817 t17751))
(.right false 385875000000000000000000000
(.stop 127 t17818 t17750)
(.stop 191 t17818 t17751))))
(.right true 163750000000000000000000000
(.stop 95 t17267 t17159)
(.left true 258652343750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17819 t17169)
(.stop 255 t17819 t17170))
(.right true 193437500000000000000000000
(.stop 95 t17820 t17169)
(.right false 385875000000000000000000000
(.stop 127 t17820 t17175)
(.stop 159 t17820 t17176))))))
(.left false 312500000000000000000000000
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17817 t17167)
(.right true 193437500000000000000000000
(.stop 95 t17817 t17173)
(.stop 319 t17817 t17174)))
(.right true 163750000000000000000000000
(.stop 95 t17818 t17167)
(.right true 193437500000000000000000000
(.stop 95 t17818 t17173)
(.left false 281250000000000000000000000
(.stop 159 t17837 t17174)
(.stop 319 t17838 t17174)))))
(.right true 163750000000000000000000000
(.stop 95 t17267 t17167)
(.left true 258652343750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17819 t17173)
(.stop 319 t17819 t17174))
(.right true 193437500000000000000000000
(.stop 95 t17820 t17173)
(.right false 471625000000000000000000000
(.stop 191 t17820 t17833)
(.left false 343750000000000000000000000
(.stop 159 t17839 t17834)
(.stop 159 t17840 t17834))))))))
(.left false 312500000000000000000000000
(.right false 428750000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17813 t17159)
(.right false 385875000000000000000000000
(.stop 95 t17813 t17750)
(.stop 127 t17813 t17751)))
(.right true 163750000000000000000000000
(.stop 63 t17814 t17159)
(.stop 127 t17814 t17160)))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17813 t17167)
(.left false 281250000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17841 t17173)
(.stop 127 t17841 t17174))
(.right true 193437500000000000000000000
(.stop 95 t17842 t17173)
(.stop 159 t17842 t17174))))
(.right true 163750000000000000000000000
(.stop 63 t17814 t17167)
(.left false 281250000000000000000000000
(.stop 127 t17843 t17168)
(.right true 193437500000000000000000000
(.stop 95 t17844 t17173)
(.stop 127 t17844 t17174))))))
(.right false 428750000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17815 t17159)
(.right false 385875000000000000000000000
(.stop 159 t17815 t17750)
(.right true 193437500000000000000000000
(.stop 95 t17815 t17845)
(.stop 127 t17815 t17176))))
(.right true 163750000000000000000000000
(.stop 95 t17816 t17159)
(.right false 385875000000000000000000000
(.stop 127 t17816 t17750)
(.left false 343750000000000000000000000
(.stop 95 t17846 t17751)
(.stop 127 t17847 t17751)))))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17815 t17167)
(.right true 193437500000000000000000000
(.stop 95 t17815 t17173)
(.left false 343750000000000000000000000
(.right false 471625000000000000000000000
(.stop 127 t17848 t17833)
(.stop 127 t17848 t17834))
(.right false 471625000000000000000000000
(.stop 127 t17849 t17833)
(.stop 159 t17849 t17834)))))
(.right true 163750000000000000000000000
(.stop 95 t17816 t17167)
(.left false 343750000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17846 t17173)
(.right false 471625000000000000000000000
(.stop 95 t17846 t17833)
(.stop 127 t17846 t17834)))
(.right true 193437500000000000000000000
(.stop 95 t17847 t17173)
(.right false 471625000000000000000000000
(.stop 127 t17847 t17833)
(.stop 127 t17847 t17834))))))))))
(.left true 215937500000000000000000000
(.right false 428750000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17260 t17159)
(.left false 437500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17821 t17169)
(.right false 385875000000000000000000000
(.stop 191 t17821 t17175)
(.stop 255 t17821 t17176)))
(.right true 193437500000000000000000000
(.stop 95 t17822 t17169)
(.right false 385875000000000000000000000
(.stop 191 t17822 t17175)
(.stop 255 t17822 t17176)))))
(.right true 163750000000000000000000000
(.stop 95 t17260 t17167)
(.left false 437500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17821 t17173)
(.left true 158984375000000000000000000
(.stop 159 t17850 t17174)
(.right false 471625000000000000000000000
(.stop 159 t17851 t17833)
(.stop 159 t17851 t17834))))
(.right true 193437500000000000000000000
(.stop 127 t17822 t17173)
(.left true 158984375000000000000000000
(.stop 159 t17852 t17174)
(.right false 471625000000000000000000000
(.stop 159 t17853 t17833)
(.stop 159 t17853 t17834)))))))
(.left true 310859375000000000000000000
(.right false 428750000000000000000000000
(.left false 437500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17270 t17159)
(.left true 258652343750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17827 t17169)
(.right false 385875000000000000000000000
(.stop 127 t17827 t17175)
(.stop 159 t17827 t17176)))
(.right true 193437500000000000000000000
(.stop 95 t17828 t17169)
(.right false 385875000000000000000000000
(.stop 159 t17828 t17175)
(.stop 159 t17828 t17176)))))
(.right true 163750000000000000000000000
(.stop 95 t17271 t17159)
(.left true 258652343750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17829 t17169)
(.right false 385875000000000000000000000
(.stop 159 t17829 t17175)
(.stop 159 t17829 t17176)))
(.right true 193437500000000000000000000
(.stop 95 t17830 t17169)
(.right false 385875000000000000000000000
(.stop 159 t17830 t17175)
(.stop 191 t17830 t17176))))))
(.left false 437500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17270 t17167)
(.left true 258652343750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17827 t17173)
(.right false 471625000000000000000000000
(.stop 159 t17827 t17833)
(.stop 159 t17827 t17834)))
(.right true 193437500000000000000000000
(.stop 95 t17828 t17173)
(.right false 471625000000000000000000000
(.stop 255 t17828 t17833)
(.left false 406250000000000000000000000
(.stop 159 t17854 t17834)
(.stop 159 t17855 t17834))))))
(.right true 163750000000000000000000000
(.stop 95 t17271 t17167)
(.left true 258652343750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17829 t17173)
(.stop 319 t17829 t17174))
(.right true 193437500000000000000000000
(.stop 95 t17830 t17173)
(.right false 471625000000000000000000000
(.stop 255 t17830 t17833)
(.stop 255 t17830 t17834)))))))
(.right false 428750000000000000000000000
(.left false 437500000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17272 t17159)
(.right true 193437500000000000000000000
(.stop 95 t17272 t17169)
(.right false 385875000000000000000000000
(.stop 127 t17272 t17175)
(.stop 191 t17272 t17176))))
(.right true 163750000000000000000000000
(.stop 95 t17273 t17159)
(.right false 385875000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17273 t17856)
(.stop 127 t17273 t17175))
(.right true 193437500000000000000000000
(.stop 95 t17273 t17845)
(.stop 159 t17273 t17176)))))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17274 t17159)
(.right true 193437500000000000000000000
(.stop 95 t17274 t17169)
(.right false 385875000000000000000000000
(.stop 159 t17274 t17175)
(.stop 319 t17274 t17176))))
(.right true 163750000000000000000000000
(.stop 95 t17275 t17159)
(.right true 193437500000000000000000000
(.stop 95 t17275 t17169)
(.right false 385875000000000000000000000
(.stop 159 t17275 t17175)
(.stop 255 t17275 t17176))))))
(.left false 437500000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17272 t17167)
(.right true 193437500000000000000000000
(.stop 95 t17272 t17173)
(.right false 471625000000000000000000000
(.left false 406250000000000000000000000
(.stop 159 t17857 t17833)
(.stop 159 t17858 t17833))
(.left false 406250000000000000000000000
(.stop 255 t17857 t17834)
(.stop 319 t17858 t17834)))))
(.right true 163750000000000000000000000
(.stop 95 t17273 t17167)
(.right true 193437500000000000000000000
(.stop 95 t17273 t17173)
(.left false 406250000000000000000000000
(.right false 471625000000000000000000000
(.stop 127 t17859 t17833)
(.stop 159 t17859 t17834))
(.right false 471625000000000000000000000
(.stop 159 t17860 t17833)
(.stop 191 t17860 t17834))))))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17274 t17167)
(.right true 193437500000000000000000000
(.stop 127 t17274 t17173)
(.right false 471625000000000000000000000
(.left false 468750000000000000000000000
(.stop 191 t17861 t17833)
(.stop 191 t17862 t17833))
(.left true 340522460937500000000000000
(.stop 191 t17863 t17834)
(.stop 319 t17864 t17834)))))
(.right true 163750000000000000000000000
(.stop 95 t17275 t17167)
(.right true 193437500000000000000000000
(.stop 127 t17275 t17173)
(.right false 471625000000000000000000000
(.left true 406967773437500000000000000
(.stop 159 t17865 t17833)
(.stop 159 t17866 t17833))
(.left true 406967773437500000000000000
(.stop 319 t17865 t17834)
(.stop 255 t17866 t17834)))))))))))
(.left false 375000000000000000000000000
(.left true 215937500000000000000000000
(.left false 312500000000000000000000000
(.right false 600250000000000000000000000
(.left true 158984375000000000000000000
(.stop 255 t17831 t17179)
(.right true 163750000000000000000000000
(.stop 95 t17832 t17183)
(.right true 193437500000000000000000000
(.stop 95 t17832 t17225)
(.left true 182714843750000000000000000
(.stop 127 t17867 t17226)
(.stop 159 t17868 t17226)))))
(.left true 158984375000000000000000000
(.stop 159 t17831 t17180)
(.right true 163750000000000000000000000
(.stop 95 t17832 t17190)
(.left true 182714843750000000000000000
(.stop 127 t17867 t17192)
(.stop 159 t17868 t17192)))))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17265 t17183)
(.left true 158984375000000000000000000
(.stop 159 t17835 t17184)
(.right true 193437500000000000000000000
(.stop 95 t17836 t17225)
(.stop 255 t17836 t17226))))
(.left true 158984375000000000000000000
(.stop 159 t17835 t17180)
(.right true 163750000000000000000000000
(.stop 95 t17836 t17190)
(.left true 182714843750000000000000000
(.stop 159 t17869 t17192)
(.stop 159 t17870 t17192))))))
(.left true 310859375000000000000000000
(.left false 312500000000000000000000000
(.right false 600250000000000000000000000
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17817 t17183)
(.right true 193437500000000000000000000
(.stop 95 t17817 t17225)
(.left false 281250000000000000000000000
(.stop 127 t17871 t17226)
(.stop 159 t17872 t17226))))
(.right true 163750000000000000000000000
(.stop 95 t17818 t17183)
(.left false 281250000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17837 t17225)
(.right false 557375000000000000000000000
(.stop 127 t17837 t17782)
(.stop 159 t17837 t17783)))
(.right true 193437500000000000000000000
(.stop 95 t17838 t17225)
(.right false 557375000000000000000000000
(.stop 159 t17838 t17782)
(.stop 159 t17838 t17783))))))
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17817 t17190)
(.left false 281250000000000000000000000
(.stop 191 t17871 t17192)
(.stop 191 t17872 t17192)))
(.right true 163750000000000000000000000
(.stop 95 t17818 t17190)
(.left false 281250000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17837 t17780)
(.right false 643125000000000000000000000
(.stop 159 t17837 t17784)
(.stop 159 t17837 t17785)))
(.right true 193437500000000000000000000
(.stop 95 t17838 t17780)
(.right false 643125000000000000000000000
(.stop 191 t17838 t17784)
(.stop 191 t17838 t17785)))))))
(.right false 600250000000000000000000000
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17819 t17183)
(.right true 193437500000000000000000000
(.stop 95 t17819 t17225)
(.left false 343750000000000000000000000
(.stop 159 t17873 t17226)
(.stop 159 t17874 t17226))))
(.right true 163750000000000000000000000
(.stop 95 t17820 t17183)
(.right true 193437500000000000000000000
(.stop 95 t17820 t17225)
(.left false 343750000000000000000000000
(.right false 557375000000000000000000000
(.stop 159 t17839 t17782)
(.stop 191 t17839 t17783))
(.right false 557375000000000000000000000
(.stop 159 t17840 t17782)
(.stop 191 t17840 t17783))))))
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17819 t17190)
(.right true 193437500000000000000000000
(.stop 95 t17819 t17780)
(.stop 191 t17819 t17781)))
(.right true 163750000000000000000000000
(.stop 95 t17820 t17190)
(.left false 343750000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17839 t17780)
(.right false 643125000000000000000000000
(.stop 191 t17839 t17784)
(.stop 191 t17839 t17785)))
(.right true 193437500000000000000000000
(.stop 95 t17840 t17780)
(.left true 283569335937500000000000000
(.stop 159 t17875 t17781)
(.stop 191 t17876 t17781))))))))
(.left false 312500000000000000000000000
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17813 t17183)
(.left false 281250000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17841 t17225)
(.right false 557375000000000000000000000
(.stop 127 t17841 t17782)
(.stop 159 t17841 t17783)))
(.right true 193437500000000000000000000
(.stop 95 t17842 t17225)
(.right false 557375000000000000000000000
(.stop 159 t17842 t17782)
(.left true 340522460937500000000000000
(.stop 127 t17877 t17783)
(.stop 127 t17878 t17783))))))
(.right true 163750000000000000000000000
(.stop 95 t17814 t17183)
(.left false 281250000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17843 t17225)
(.left true 406967773437500000000000000
(.stop 127 t17879 t17226)
(.stop 95 t17880 t17226)))
(.right true 193437500000000000000000000
(.stop 95 t17844 t17225)
(.left true 406967773437500000000000000
(.right false 557375000000000000000000000
(.stop 95 t17881 t17782)
(.stop 127 t17881 t17783))
(.stop 127 t17882 t17226))))))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17813 t17190)
(.left false 281250000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17841 t17780)
(.left true 340522460937500000000000000
(.right false 643125000000000000000000000
(.stop 127 t17883 t17784)
(.stop 159 t17883 t17785))
(.right false 643125000000000000000000000
(.stop 127 t17884 t17784)
(.stop 255 t17884 t17785))))
(.right true 193437500000000000000000000
(.stop 95 t17842 t17780)
(.left true 340522460937500000000000000
(.right false 643125000000000000000000000
(.stop 159 t17877 t17784)
(.stop 159 t17877 t17785))
(.right false 643125000000000000000000000
(.stop 191 t17878 t17784)
(.right true 212734375000000000000000000
(.stop 95 t17878 t17885)
(.stop 255 t17878 t17886)))))))
(.right true 163750000000000000000000000
(.stop 95 t17814 t17190)
(.left false 281250000000000000000000000
(.left true 406967773437500000000000000
(.right true 193437500000000000000000000
(.stop 95 t17879 t17780)
(.right false 643125000000000000000000000
(.stop 127 t17879 t17784)
(.stop 191 t17879 t17785)))
(.right true 193437500000000000000000000
(.stop 95 t17880 t17780)
(.right false 643125000000000000000000000
(.stop 95 t17880 t17784)
(.stop 127 t17880 t17785))))
(.left true 406967773437500000000000000
(.right true 193437500000000000000000000
(.stop 95 t17881 t17780)
(.right false 643125000000000000000000000
(.stop 159 t17881 t17784)
(.right true 212734375000000000000000000
(.stop 95 t17881 t17885)
(.stop 191 t17881 t17886))))
(.right true 193437500000000000000000000
(.stop 95 t17882 t17780)
(.right false 643125000000000000000000000
(.stop 127 t17882 t17784)
(.right true 212734375000000000000000000
(.stop 95 t17882 t17885)
(.stop 159 t17882 t17886)))))))))
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17815 t17183)
(.left false 343750000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17848 t17225)
(.right false 557375000000000000000000000
(.stop 255 t17848 t17782)
(.left true 340522460937500000000000000
(.stop 159 t17887 t17783)
(.stop 159 t17888 t17783))))
(.right true 193437500000000000000000000
(.stop 95 t17849 t17225)
(.right false 557375000000000000000000000
(.left true 340522460937500000000000000
(.stop 159 t17889 t17782)
(.stop 159 t17890 t17782))
(.left true 340522460937500000000000000
(.stop 159 t17889 t17783)
(.stop 191 t17890 t17783))))))
(.right true 163750000000000000000000000
(.stop 95 t17816 t17183)
(.left false 343750000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17846 t17225)
(.left true 406967773437500000000000000
(.right false 557375000000000000000000000
(.stop 127 t17891 t17782)
(.stop 159 t17891 t17783))
(.right false 557375000000000000000000000
(.stop 95 t17892 t17782)
(.stop 127 t17892 t17783))))
(.right true 193437500000000000000000000
(.stop 95 t17847 t17225)
(.left true 406967773437500000000000000
(.right false 557375000000000000000000000
(.stop 127 t17893 t17782)
(.stop 159 t17893 t17783))
(.right false 557375000000000000000000000
(.stop 127 t17894 t17782)
(.stop 159 t17894 t17783)))))))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17815 t17190)
(.left false 343750000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17848 t17780)
(.left true 340522460937500000000000000
(.right false 643125000000000000000000000
(.stop 159 t17887 t17784)
(.stop 191 t17887 t17785))
(.right false 643125000000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t17888 t17895)
(.stop 159 t17888 t17896))
(.right true 212734375000000000000000000
(.stop 95 t17888 t17885)
(.stop 359 t17888 t17886)))))
(.right true 193437500000000000000000000
(.stop 95 t17849 t17780)
(.left true 340522460937500000000000000
(.right false 643125000000000000000000000
(.stop 191 t17889 t17784)
(.stop 191 t17889 t17785))
(.right false 643125000000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t17890 t17895)
(.stop 191 t17890 t17896))
(.right true 212734375000000000000000000
(.stop 95 t17890 t17885)
(.left false 359375000000000000000000000
(.stop 191 t17897 t17886)
(.stop 191 t17898 t17886))))))))
(.right true 163750000000000000000000000
(.stop 95 t17816 t17190)
(.left false 343750000000000000000000000
(.left true 406967773437500000000000000
(.right true 193437500000000000000000000
(.stop 95 t17891 t17780)
(.right false 643125000000000000000000000
(.stop 255 t17891 t17784)
(.right true 212734375000000000000000000
(.stop 95 t17891 t17885)
(.left false 328125000000000000000000000
(.stop 159 t17899 t17886)
(.stop 255 t17900 t17886)))))
(.right true 193437500000000000000000000
(.stop 95 t17892 t17780)
(.right false 643125000000000000000000000
(.stop 191 t17892 t17784)
(.right true 212734375000000000000000000
(.stop 95 t17892 t17885)
(.left false 328125000000000000000000000
(.stop 159 t17901 t17886)
(.stop 191 t17902 t17886))))))
(.left true 406967773437500000000000000
(.right true 193437500000000000000000000
(.stop 95 t17893 t17780)
(.right false 643125000000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t17893 t17895)
(.stop 191 t17893 t17896))
(.right true 212734375000000000000000000
(.stop 95 t17893 t17885)
(.left true 389466552734375000000000000
(.stop 319 t17903 t17886)
(.left false 359375000000000000000000000
(.stop 191 t17904 t17886)
(.stop 191 t17905 t17886))))))
(.right true 193437500000000000000000000
(.stop 95 t17894 t17780)
(.right false 643125000000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t17894 t17895)
(.stop 191 t17894 t17896))
(.right true 212734375000000000000000000
(.stop 95 t17894 t17885)
(.left true 425062255859375000000000000
(.stop 359 t17906 t17886)
(.stop 255 t17907 t17886)))))))))))))
(.left true 215937500000000000000000000
(.right false 600250000000000000000000000
(.left false 437500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17821 t17183)
(.left true 158984375000000000000000000
(.stop 159 t17850 t17184)
(.right true 193437500000000000000000000
(.stop 95 t17851 t17225)
(.stop 191 t17851 t17226))))
(.right true 163750000000000000000000000
(.stop 95 t17822 t17183)
(.left true 158984375000000000000000000
(.stop 159 t17852 t17184)
(.right true 193437500000000000000000000
(.stop 95 t17853 t17225)
(.stop 191 t17853 t17226)))))
(.left false 437500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17821 t17190)
(.left true 158984375000000000000000000
(.stop 127 t17850 t17192)
(.stop 255 t17851 t17192)))
(.right true 163750000000000000000000000
(.stop 95 t17822 t17190)
(.left true 158984375000000000000000000
(.stop 127 t17852 t17192)
(.stop 191 t17853 t17192)))))
(.left true 310859375000000000000000000
(.left false 437500000000000000000000000
(.right false 600250000000000000000000000
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17827 t17183)
(.right true 193437500000000000000000000
(.stop 95 t17827 t17225)
(.stop 255 t17827 t17226)))
(.right true 163750000000000000000000000
(.stop 95 t17828 t17183)
(.right true 193437500000000000000000000
(.stop 95 t17828 t17225)
(.right false 557375000000000000000000000
(.left false 406250000000000000000000000
(.stop 159 t17854 t17782)
(.stop 159 t17855 t17782))
(.left false 406250000000000000000000000
(.stop 191 t17854 t17783)
(.stop 159 t17855 t17783))))))
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17827 t17190)
(.right true 193437500000000000000000000
(.stop 95 t17827 t17780)
(.stop 159 t17827 t17781)))
(.right true 163750000000000000000000000
(.stop 95 t17828 t17190)
(.right true 193437500000000000000000000
(.stop 95 t17828 t17780)
(.left false 406250000000000000000000000
(.stop 319 t17854 t17781)
(.stop 255 t17855 t17781))))))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17271 t17183)
(.left true 258652343750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17829 t17225)
(.stop 191 t17829 t17226))
(.right true 193437500000000000000000000
(.stop 127 t17830 t17225)
(.right false 557375000000000000000000000
(.stop 255 t17830 t17782)
(.stop 255 t17830 t17783)))))
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17829 t17190)
(.stop 191 t17829 t17192))
(.right true 163750000000000000000000000
(.stop 95 t17830 t17190)
(.right true 193437500000000000000000000
(.stop 127 t17830 t17780)
(.left true 283569335937500000000000000
(.stop 159 t17908 t17781)
(.stop 191 t17909 t17781)))))))
(.left false 437500000000000000000000000
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17272 t17183)
(.right true 193437500000000000000000000
(.stop 127 t17272 t17225)
(.left false 406250000000000000000000000
(.right false 557375000000000000000000000
(.left true 340522460937500000000000000
(.stop 159 t17910 t17782)
(.stop 159 t17911 t17782))
(.left true 340522460937500000000000000
(.stop 159 t17910 t17783)
(.stop 255 t17911 t17783)))
(.right false 557375000000000000000000000
(.left true 340522460937500000000000000
(.stop 159 t17912 t17782)
(.stop 191 t17913 t17782))
(.left true 340522460937500000000000000
(.stop 159 t17912 t17783)
(.stop 191 t17913 t17783))))))
(.right true 163750000000000000000000000
(.stop 95 t17273 t17183)
(.left false 406250000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17859 t17225)
(.left true 406967773437500000000000000
(.right false 557375000000000000000000000
(.stop 159 t17914 t17782)
(.stop 191 t17914 t17783))
(.right false 557375000000000000000000000
(.stop 127 t17915 t17782)
(.stop 159 t17915 t17783))))
(.right true 193437500000000000000000000
(.stop 95 t17860 t17225)
(.left true 406967773437500000000000000
(.right false 557375000000000000000000000
(.stop 159 t17916 t17782)
(.stop 255 t17916 t17783))
(.right false 557375000000000000000000000
(.stop 159 t17917 t17782)
(.stop 191 t17917 t17783)))))))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17272 t17190)
(.left false 406250000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17857 t17780)
(.left true 340522460937500000000000000
(.stop 319 t17910 t17781)
(.right false 643125000000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t17911 t17895)
(.stop 191 t17911 t17896))
(.right true 212734375000000000000000000
(.stop 95 t17911 t17885)
(.stop 255 t17911 t17886)))))
(.right true 193437500000000000000000000
(.stop 127 t17858 t17780)
(.left true 340522460937500000000000000
(.stop 255 t17912 t17781)
(.right false 643125000000000000000000000
(.stop 255 t17913 t17784)
(.stop 255 t17913 t17785))))))
(.right true 163750000000000000000000000
(.stop 95 t17273 t17190)
(.left false 406250000000000000000000000
(.left true 406967773437500000000000000
(.right true 193437500000000000000000000
(.stop 95 t17914 t17780)
(.right false 643125000000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t17914 t17895)
(.stop 255 t17914 t17896))
(.right true 212734375000000000000000000
(.stop 95 t17914 t17885)
(.left true 389466552734375000000000000
(.stop 255 t17918 t17886)
(.left false 390625000000000000000000000
(.stop 191 t17919 t17886)
(.stop 191 t17920 t17886))))))
(.right true 193437500000000000000000000
(.stop 95 t17915 t17780)
(.right false 643125000000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t17915 t17895)
(.stop 255 t17915 t17896))
(.right true 212734375000000000000000000
(.stop 95 t17915 t17885)
(.left true 425062255859375000000000000
(.left false 390625000000000000000000000
(.stop 191 t17921 t17886)
(.stop 191 t17922 t17886))
(.stop 255 t17923 t17886))))))
(.left true 406967773437500000000000000
(.right true 193437500000000000000000000
(.stop 95 t17916 t17780)
(.right false 643125000000000000000000000
(.right true 212734375000000000000000000
(.stop 127 t17916 t17895)
(.stop 255 t17916 t17896))
(.right true 212734375000000000000000000
(.stop 127 t17916 t17885)
(.left true 389466552734375000000000000
(.stop 191 t17924 t17886)
(.stop 255 t17925 t17886)))))
(.right true 193437500000000000000000000
(.stop 95 t17917 t17780)
(.right false 643125000000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t17917 t17895)
(.stop 255 t17917 t17896))
(.right true 212734375000000000000000000
(.stop 127 t17917 t17885)
(.left true 425062255859375000000000000
(.stop 319 t17926 t17886)
(.stop 255 t17927 t17886))))))))))
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17274 t17183)
(.right true 193437500000000000000000000
(.stop 127 t17274 t17225)
(.left true 340522460937500000000000000
(.right false 557375000000000000000000000
(.stop 191 t17863 t17782)
(.stop 255 t17863 t17783))
(.right false 557375000000000000000000000
(.left false 468750000000000000000000000
(.stop 159 t17928 t17782)
(.stop 159 t17929 t17782))
(.left false 468750000000000000000000000
(.stop 191 t17928 t17783)
(.stop 159 t17929 t17783))))))
(.right true 163750000000000000000000000
(.stop 95 t17275 t17183)
(.right true 193437500000000000000000000
(.stop 127 t17275 t17225)
(.left true 406967773437500000000000000
(.left false 468750000000000000000000000
(.right false 557375000000000000000000000
(.stop 191 t17930 t17782)
(.stop 255 t17930 t17783))
(.right false 557375000000000000000000000
(.stop 191 t17931 t17782)
(.stop 191 t17931 t17783)))
(.left false 468750000000000000000000000
(.right false 557375000000000000000000000
(.stop 159 t17932 t17782)
(.stop 191 t17932 t17783))
(.right false 557375000000000000000000000
(.stop 159 t17933 t17782)
(.stop 191 t17933 t17783)))))))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17274 t17190)
(.right true 193437500000000000000000000
(.stop 127 t17274 t17780)
(.left true 340522460937500000000000000
(.left false 468750000000000000000000000
(.stop 191 t17934 t17781)
(.stop 159 t17935 t17781))
(.left false 468750000000000000000000000
(.right false 643125000000000000000000000
(.stop 191 t17928 t17784)
(.stop 191 t17928 t17785))
(.stop 255 t17929 t17781)))))
(.right true 163750000000000000000000000
(.stop 127 t17275 t17190)
(.left true 406967773437500000000000000
(.right true 193437500000000000000000000
(.stop 127 t17865 t17780)
(.left false 468750000000000000000000000
(.right false 643125000000000000000000000
(.stop 359 t17930 t17784)
(.right true 212734375000000000000000000
(.stop 127 t17930 t17885)
(.stop 255 t17930 t17886)))
(.right false 643125000000000000000000000
(.stop 255 t17931 t17784)
(.stop 255 t17931 t17785))))
(.right true 193437500000000000000000000
(.stop 127 t17866 t17780)
(.left false 468750000000000000000000000
(.right false 643125000000000000000000000
(.stop 319 t17932 t17784)
(.right true 212734375000000000000000000
(.stop 127 t17932 t17885)
(.left true 425062255859375000000000000
(.stop 255 t17936 t17886)
(.stop 255 t17937 t17886))))
(.right false 643125000000000000000000000
(.stop 255 t17933 t17784)
(.right true 212734375000000000000000000
(.stop 127 t17933 t17885)
(.stop 255 t17933 t17886)))))))))))))))
(.right false 343000000000000000000000000
(.left true 823437500000000000000000000
(.left false 375000000000000000000000000
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.left false 312500000000000000000000000
(.stop 63 t17279 t17727)
(.stop 63 t17280 t17727))
(.stop 63 t17281 t17727))
(.left true 614609375000000000000000000
(.left false 312500000000000000000000000
(.right false 257250000000000000000000000
(.stop 63 t17279 t17133)
(.stop 95 t17279 t17731))
(.right false 257250000000000000000000000
(.stop 95 t17280 t17133)
(.left true 524433593750000000000000000
(.stop 95 t17292 t17731)
(.stop 63 t17293 t17731))))
(.left false 312500000000000000000000000
(.stop 47 t17282 t17800)
(.stop 63 t17283 t17800))))
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.left false 437500000000000000000000000
(.stop 127 t17284 t17727)
(.right false 85750000000000000000000000
(.stop 63 t17285 t17131)
(.stop 95 t17285 t17132)))
(.left false 437500000000000000000000000
(.stop 63 t17288 t17727)
(.stop 95 t17289 t17727)))
(.left true 614609375000000000000000000
(.right false 257250000000000000000000000
(.left false 437500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t17298 t17133)
(.stop 63 t17299 t17133))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17286 t17134)
(.stop 95 t17286 t17735))
(.stop 63 t17287 t17133)))
(.left false 437500000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t17298 t17731)
(.stop 63 t17299 t17731))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17286 t17137)
(.right false 300125000000000000000000000
(.stop 95 t17286 t17141)
(.stop 127 t17286 t17142)))
(.stop 95 t17287 t17731))))
(.left false 437500000000000000000000000
(.right false 257250000000000000000000000
(.stop 63 t17288 t17133)
(.stop 63 t17288 t17731))
(.right false 257250000000000000000000000
(.stop 95 t17289 t17133)
(.left true 714277343750000000000000000
(.stop 63 t17290 t17731)
(.stop 63 t17291 t17731)))))))
(.left false 375000000000000000000000000
(.left true 1070234375000000000000000000
(.stop 63 t17304 t17801)
(.stop 31 t17305 t17801))
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.stop 63 t17938 t17727)
(.left false 437500000000000000000000000
(.stop 47 t17306 t17800)
(.stop 63 t17307 t17800)))
(.stop 47 t17308 t17801))))
(.left true 823437500000000000000000000
(.left false 375000000000000000000000000
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.left false 312500000000000000000000000
(.right false 428750000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t17294 t17166)
(.stop 63 t17295 t17166))
(.left true 524433593750000000000000000
(.stop 127 t17294 t17162)
(.stop 63 t17295 t17162)))
(.right false 428750000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t17292 t17166)
(.stop 63 t17293 t17166))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17292 t17167)
(.left false 343750000000000000000000000
(.stop 95 t17939 t17168)
(.stop 127 t17940 t17168)))
(.stop 95 t17293 t17162))))
(.left false 312500000000000000000000000
(.stop 63 t17282 t17802)
(.left true 714277343750000000000000000
(.stop 63 t17296 t17802)
(.stop 47 t17297 t17802))))
(.left true 614609375000000000000000000
(.left false 312500000000000000000000000
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17294 t17183)
(.left false 281250000000000000000000000
(.stop 95 t17941 t17184)
(.stop 127 t17942 t17184)))
(.left false 281250000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17941 t17190)
(.left true 482905273437500000000000000
(.stop 127 t17943 t17192)
(.stop 95 t17944 t17192)))
(.right true 163750000000000000000000000
(.stop 63 t17942 t17190)
(.left true 482905273437500000000000000
(.right true 193437500000000000000000000
(.stop 95 t17945 t17780)
(.stop 127 t17945 t17781))
(.stop 95 t17946 t17192)))))
(.right false 600250000000000000000000000
(.stop 95 t17295 t17179)
(.stop 95 t17295 t17180)))
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17292 t17183)
(.left false 343750000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t17947 t17184)
(.stop 95 t17948 t17184))
(.left true 482905273437500000000000000
(.right true 193437500000000000000000000
(.stop 95 t17949 t17225)
(.stop 127 t17949 t17226))
(.stop 95 t17950 t17184))))
(.right true 163750000000000000000000000
(.stop 95 t17292 t17190)
(.left false 343750000000000000000000000
(.left true 482905273437500000000000000
(.right true 193437500000000000000000000
(.stop 95 t17947 t17780)
(.right false 643125000000000000000000000
(.stop 95 t17947 t17784)
(.stop 159 t17947 t17785)))
(.stop 127 t17948 t17192))
(.left true 482905273437500000000000000
(.right true 193437500000000000000000000
(.stop 95 t17949 t17780)
(.right false 643125000000000000000000000
(.stop 127 t17949 t17784)
(.right true 212734375000000000000000000
(.stop 95 t17949 t17885)
(.stop 191 t17949 t17886))))
(.right true 193437500000000000000000000
(.stop 95 t17950 t17780)
(.stop 127 t17950 t17781))))))
(.right false 600250000000000000000000000
(.stop 95 t17293 t17179)
(.left false 343750000000000000000000000
(.stop 95 t17951 t17180)
(.stop 127 t17952 t17180)))))
(.left false 312500000000000000000000000
(.stop 95 t17282 t17807)
(.left true 714277343750000000000000000
(.stop 95 t17296 t17807)
(.stop 63 t17297 t17807)))))
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.left false 437500000000000000000000000
(.right false 428750000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17298 t17159)
(.right false 385875000000000000000000000
(.stop 95 t17298 t17750)
(.stop 127 t17298 t17751)))
(.stop 95 t17299 t17166))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17298 t17167)
(.left false 406250000000000000000000000
(.left true 482905273437500000000000000
(.stop 127 t17953 t17168)
(.stop 95 t17954 t17168))
(.left true 482905273437500000000000000
(.stop 255 t17955 t17168)
(.stop 95 t17956 t17168))))
(.stop 95 t17299 t17162)))
(.right false 428750000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17286 t17159)
(.right true 193437500000000000000000000
(.stop 95 t17286 t17169)
(.right false 385875000000000000000000000
(.stop 127 t17286 t17175)
(.stop 127 t17286 t17176))))
(.stop 127 t17287 t17166))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17286 t17167)
(.right true 193437500000000000000000000
(.stop 127 t17286 t17173)
(.left true 482905273437500000000000000
(.left false 468750000000000000000000000
(.stop 127 t17957 t17174)
(.stop 159 t17958 t17174))
(.stop 127 t17959 t17174))))
(.right true 163750000000000000000000000
(.stop 95 t17287 t17167)
(.stop 159 t17287 t17168)))))
(.left false 437500000000000000000000000
(.left true 714277343750000000000000000
(.right false 428750000000000000000000000
(.stop 63 t17300 t17166)
(.stop 63 t17300 t17162))
(.stop 63 t17301 t17802))
(.right false 428750000000000000000000000
(.left true 714277343750000000000000000
(.stop 95 t17290 t17166)
(.stop 63 t17291 t17166))
(.left true 714277343750000000000000000
(.stop 95 t17290 t17162)
(.stop 63 t17291 t17162)))))
(.left true 614609375000000000000000000
(.left false 437500000000000000000000000
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17298 t17183)
(.left false 406250000000000000000000000
(.left true 482905273437500000000000000
(.right true 193437500000000000000000000
(.stop 95 t17953 t17225)
(.stop 255 t17953 t17226))
(.stop 127 t17954 t17184))
(.left true 482905273437500000000000000
(.right true 193437500000000000000000000
(.stop 95 t17955 t17225)
(.right false 557375000000000000000000000
(.stop 127 t17955 t17782)
(.stop 159 t17955 t17783)))
(.stop 159 t17956 t17184))))
(.right true 163750000000000000000000000
(.stop 95 t17298 t17190)
(.left false 406250000000000000000000000
(.left true 482905273437500000000000000
(.right true 193437500000000000000000000
(.stop 95 t17953 t17780)
(.right false 643125000000000000000000000
(.stop 191 t17953 t17784)
(.right true 212734375000000000000000000
(.stop 95 t17953 t17885)
(.left true 463031005859375000000000000
(.stop 191 t17960 t17886)
(.stop 127 t17961 t17886)))))
(.right true 193437500000000000000000000
(.stop 95 t17954 t17780)
(.stop 191 t17954 t17781)))
(.left true 482905273437500000000000000
(.right true 193437500000000000000000000
(.stop 95 t17955 t17780)
(.right false 643125000000000000000000000
(.stop 255 t17955 t17784)
(.right true 212734375000000000000000000
(.stop 95 t17955 t17885)
(.left true 463031005859375000000000000
(.stop 191 t17962 t17886)
(.stop 159 t17963 t17886)))))
(.right true 193437500000000000000000000
(.stop 95 t17956 t17780)
(.right false 643125000000000000000000000
(.stop 127 t17956 t17784)
(.stop 159 t17956 t17785)))))))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17299 t17183)
(.stop 191 t17299 t17184))
(.right true 163750000000000000000000000
(.stop 95 t17299 t17190)
(.left false 406250000000000000000000000
(.stop 127 t17964 t17192)
(.left true 568334960937500000000000000
(.stop 127 t17965 t17192)
(.stop 95 t17966 t17192))))))
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17286 t17183)
(.left true 482905273437500000000000000
(.right true 193437500000000000000000000
(.stop 127 t17967 t17225)
(.left false 468750000000000000000000000
(.right false 557375000000000000000000000
(.stop 127 t17957 t17782)
(.stop 159 t17957 t17783))
(.right false 557375000000000000000000000
(.stop 159 t17958 t17782)
(.stop 159 t17958 t17783))))
(.left false 468750000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17968 t17225)
(.stop 127 t17968 t17226))
(.right true 193437500000000000000000000
(.stop 95 t17969 t17225)
(.stop 159 t17969 t17226)))))
(.right true 163750000000000000000000000
(.stop 159 t17286 t17190)
(.left true 482905273437500000000000000
(.left false 468750000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17957 t17780)
(.right false 643125000000000000000000000
(.stop 255 t17957 t17784)
(.right true 212734375000000000000000000
(.stop 127 t17957 t17885)
(.stop 319 t17957 t17886))))
(.right true 193437500000000000000000000
(.stop 127 t17958 t17780)
(.right false 643125000000000000000000000
(.stop 255 t17958 t17784)
(.right true 212734375000000000000000000
(.stop 127 t17958 t17885)
(.stop 255 t17958 t17886)))))
(.left false 468750000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17968 t17780)
(.right false 643125000000000000000000000
(.stop 127 t17968 t17784)
(.stop 159 t17968 t17785)))
(.right true 193437500000000000000000000
(.stop 127 t17969 t17780)
(.right false 643125000000000000000000000
(.stop 159 t17969 t17784)
(.stop 191 t17969 t17785)))))))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17287 t17183)
(.left true 568334960937500000000000000
(.stop 191 t17970 t17184)
(.stop 95 t17971 t17184)))
(.right true 163750000000000000000000000
(.stop 127 t17287 t17190)
(.left true 568334960937500000000000000
(.left false 468750000000000000000000000
(.stop 159 t17972 t17192)
(.stop 191 t17973 t17192))
(.stop 127 t17971 t17192))))))
(.left false 437500000000000000000000000
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.stop 95 t17300 t17179)
(.stop 95 t17300 t17180))
(.stop 95 t17301 t17807))
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.stop 127 t17290 t17179)
(.left true 663256835937500000000000000
(.stop 127 t17974 t17180)
(.stop 95 t17975 t17180)))
(.right false 600250000000000000000000000
(.stop 95 t17291 t17179)
(.stop 95 t17291 t17180)))))))
(.left false 375000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.stop 47 t17304 t17802)
(.stop 95 t17304 t17807))
(.stop 47 t17305 t17812))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.left false 437500000000000000000000000
(.stop 47 t17306 t17802)
(.stop 63 t17307 t17802))
(.left false 437500000000000000000000000
(.stop 63 t17306 t17807)
(.left true 942089843750000000000000000
(.stop 63 t17309 t17807)
(.stop 47 t17310 t17807))))
(.right false 514500000000000000000000000
(.stop 47 t17308 t17802)
(.stop 47 t17308 t17807))))))))
(.left true 2873750000000000000000000000
(.left false 250000000000000000000000000
(.left true 2038437500000000000000000000
(.right false 343000000000000000000000000
(.stop 47 t17311 t17801)
(.left false 125000000000000000000000000
(.stop 31 t17312 t17812)
(.stop 31 t17313 t17812)))
(.stop 31 t17314 t17976))
(.left true 2038437500000000000000000000
(.left false 375000000000000000000000000
(.right false 343000000000000000000000000
(.stop 31 t17316 t17801)
(.stop 31 t17316 t17812))
(.right false 343000000000000000000000000
(.stop 31 t17317 t17801)
(.stop 63 t17317 t17812)))
(.left false 375000000000000000000000000
(.stop 23 t17318 t17976)
(.stop 23 t17319 t17976))))
(.left false 250000000000000000000000000
(.left true 3860937500000000000000000000
(.stop 23 t17320 t17976)
(.stop 15 t17321 t17976))
(.left true 3860937500000000000000000000
(.stop 23 t17322 t17976)
(.stop 23 t17323 t17976)))))
(.left true 1355000000000000000000000000
(.left false 750000000000000000000000000
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.right false 171500000000000000000000000
(.left false 625000000000000000000000000
(.left true 215937500000000000000000000
(.right false 85750000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17324 t17194)
(.stop 127 t17324 t17195))
(.right true 163750000000000000000000000
(.stop 95 t17324 t17143)
(.right false 128625000000000000000000000
(.stop 127 t17324 t17145)
(.right true 193437500000000000000000000
(.stop 95 t17324 t17977)
(.stop 95 t17324 t17978)))))
(.right false 85750000000000000000000000
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17325 t17194)
(.left false 562500000000000000000000000
(.stop 95 t17979 t17195)
(.stop 127 t17980 t17195)))
(.left false 562500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17328 t17194)
(.stop 95 t17328 t17195))
(.right true 163750000000000000000000000
(.stop 95 t17330 t17194)
(.stop 127 t17330 t17195))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17325 t17143)
(.right false 128625000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t17979 t17145)
(.stop 127 t17980 t17145))
(.left false 562500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17979 t17977)
(.stop 95 t17979 t17978))
(.right true 193437500000000000000000000
(.stop 95 t17980 t17977)
(.stop 127 t17980 t17978)))))
(.left false 562500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17328 t17143)
(.right false 128625000000000000000000000
(.stop 95 t17328 t17145)
(.left true 372558593750000000000000000
(.stop 95 t17338 t17146)
(.stop 95 t17339 t17146))))
(.right true 163750000000000000000000000
(.stop 95 t17330 t17143)
(.right false 128625000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t17340 t17145)
(.stop 95 t17341 t17145))
(.left true 372558593750000000000000000
(.stop 127 t17340 t17146)
(.stop 127 t17341 t17146))))))))
(.right false 85750000000000000000000000
(.left true 215937500000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17331 t17194)
(.stop 127 t17331 t17195))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17332 t17194)
(.right false 42875000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t17981 t17982)
(.stop 95 t17983 t17982))
(.left false 687500000000000000000000000
(.stop 95 t17981 t17984)
(.stop 127 t17983 t17984))))
(.left false 687500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17334 t17194)
(.left true 372558593750000000000000000
(.stop 127 t17985 t17195)
(.stop 95 t17344 t17195)))
(.right true 163750000000000000000000000
(.stop 95 t17335 t17194)
(.left true 372558593750000000000000000
(.right false 42875000000000000000000000
(.stop 95 t17986 t17982)
(.stop 95 t17986 t17984))
(.right false 42875000000000000000000000
(.stop 95 t17345 t17982)
(.stop 95 t17345 t17984)))))))
(.left true 215937500000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17331 t17143)
(.right false 128625000000000000000000000
(.stop 127 t17331 t17145)
(.right true 193437500000000000000000000
(.stop 95 t17331 t17977)
(.stop 95 t17331 t17978))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17332 t17143)
(.right false 128625000000000000000000000
(.left false 687500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17981 t17987)
(.stop 95 t17981 t17988))
(.right true 193437500000000000000000000
(.stop 95 t17983 t17987)
(.stop 95 t17983 t17988)))
(.left false 687500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17981 t17977)
(.stop 127 t17981 t17978))
(.right true 193437500000000000000000000
(.stop 95 t17983 t17977)
(.left true 258652343750000000000000000
(.stop 95 t17989 t17978)
(.stop 127 t17990 t17978))))))
(.right true 163750000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t17334 t17143)
(.stop 95 t17335 t17143))
(.left false 687500000000000000000000000
(.right false 128625000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t17985 t17145)
(.stop 127 t17344 t17145))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17985 t17977)
(.stop 127 t17985 t17978))
(.right true 193437500000000000000000000
(.stop 95 t17344 t17977)
(.stop 95 t17344 t17978))))
(.right false 128625000000000000000000000
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17986 t17987)
(.stop 95 t17986 t17988))
(.right true 193437500000000000000000000
(.stop 95 t17345 t17987)
(.stop 95 t17345 t17988)))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17986 t17977)
(.stop 127 t17986 t17978))
(.right true 193437500000000000000000000
(.stop 95 t17345 t17977)
(.stop 127 t17345 t17978))))))))))
(.left false 625000000000000000000000000
(.right false 257250000000000000000000000
(.left true 215937500000000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17324 t17147)
(.right true 193437500000000000000000000
(.stop 95 t17324 t17825)
(.stop 159 t17324 t17826)))
(.right true 163750000000000000000000000
(.stop 95 t17324 t17149)
(.right true 193437500000000000000000000
(.stop 95 t17324 t17823)
(.left false 562500000000000000000000000
(.stop 127 t17991 t17824)
(.stop 127 t17992 t17824)))))
(.left true 310859375000000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17325 t17147)
(.left false 562500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17979 t17825)
(.stop 127 t17979 t17826))
(.right true 193437500000000000000000000
(.stop 95 t17980 t17825)
(.left true 258652343750000000000000000
(.stop 95 t17993 t17826)
(.stop 127 t17994 t17826)))))
(.right true 163750000000000000000000000
(.stop 95 t17325 t17149)
(.left false 562500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17979 t17823)
(.left true 258652343750000000000000000
(.stop 127 t17995 t17824)
(.stop 127 t17996 t17824)))
(.right true 193437500000000000000000000
(.stop 95 t17980 t17823)
(.left true 258652343750000000000000000
(.stop 127 t17993 t17824)
(.stop 127 t17994 t17824))))))
(.right false 214375000000000000000000000
(.left false 562500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17328 t17147)
(.left true 372558593750000000000000000
(.stop 127 t17338 t17135)
(.stop 127 t17339 t17135)))
(.right true 163750000000000000000000000
(.stop 95 t17330 t17147)
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17340 t17825)
(.stop 127 t17340 t17826))
(.right true 193437500000000000000000000
(.stop 95 t17341 t17825)
(.stop 127 t17341 t17826)))))
(.left false 562500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17328 t17149)
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17338 t17823)
(.stop 127 t17338 t17824))
(.right true 193437500000000000000000000
(.stop 95 t17339 t17823)
(.stop 127 t17339 t17824))))
(.right true 163750000000000000000000000
(.stop 95 t17330 t17149)
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17340 t17823)
(.stop 159 t17340 t17824))
(.right true 193437500000000000000000000
(.stop 95 t17341 t17823)
(.stop 127 t17341 t17824))))))))
(.left true 215937500000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17324 t17137)
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17324 t17205)
(.left false 562500000000000000000000000
(.stop 159 t17991 t17206)
(.stop 159 t17992 t17206)))
(.right true 193437500000000000000000000
(.stop 95 t17324 t17155)
(.left false 562500000000000000000000000
(.stop 191 t17991 t17156)
(.stop 191 t17992 t17156)))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17325 t17137)
(.right false 300125000000000000000000000
(.left false 562500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17979 t17205)
(.left true 258652343750000000000000000
(.stop 127 t17995 t17206)
(.stop 159 t17996 t17206)))
(.right true 193437500000000000000000000
(.stop 95 t17980 t17205)
(.left true 258652343750000000000000000
(.stop 127 t17993 t17206)
(.stop 159 t17994 t17206))))
(.left false 562500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17979 t17155)
(.left true 258652343750000000000000000
(.stop 159 t17995 t17156)
(.stop 159 t17996 t17156)))
(.right true 193437500000000000000000000
(.stop 95 t17980 t17155)
(.left true 258652343750000000000000000
(.stop 159 t17993 t17156)
(.stop 191 t17994 t17156))))))
(.left false 562500000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17328 t17137)
(.left true 372558593750000000000000000
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17338 t17205)
(.stop 159 t17338 t17206))
(.right true 193437500000000000000000000
(.stop 95 t17338 t17155)
(.stop 159 t17338 t17156)))
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17339 t17205)
(.stop 127 t17339 t17206))
(.right true 193437500000000000000000000
(.stop 95 t17339 t17155)
(.stop 159 t17339 t17156)))))
(.right true 163750000000000000000000000
(.stop 159 t17330 t17137)
(.left true 372558593750000000000000000
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17340 t17205)
(.stop 191 t17340 t17206))
(.right true 193437500000000000000000000
(.stop 95 t17340 t17155)
(.stop 255 t17340 t17156)))
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17341 t17205)
(.stop 159 t17341 t17206))
(.right true 193437500000000000000000000
(.stop 95 t17341 t17155)
(.stop 191 t17341 t17156)))))))))
(.right false 257250000000000000000000000
(.left true 215937500000000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17331 t17147)
(.right true 193437500000000000000000000
(.stop 95 t17331 t17825)
(.stop 127 t17331 t17826)))
(.right true 163750000000000000000000000
(.stop 95 t17331 t17149)
(.right true 193437500000000000000000000
(.stop 95 t17331 t17823)
(.stop 319 t17331 t17824))))
(.left true 310859375000000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17332 t17147)
(.left false 687500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17981 t17825)
(.left true 258652343750000000000000000
(.stop 127 t17997 t17826)
(.stop 127 t17998 t17826)))
(.right true 193437500000000000000000000
(.stop 95 t17983 t17825)
(.left true 258652343750000000000000000
(.stop 127 t17989 t17826)
(.stop 127 t17990 t17826)))))
(.right true 163750000000000000000000000
(.stop 95 t17332 t17149)
(.right true 193437500000000000000000000
(.stop 95 t17332 t17823)
(.left false 687500000000000000000000000
(.left true 258652343750000000000000000
(.stop 127 t17997 t17824)
(.stop 159 t17998 t17824))
(.left true 258652343750000000000000000
(.stop 127 t17989 t17824)
(.stop 159 t17990 t17824))))))
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t17333 t17147)
(.left false 687500000000000000000000000
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17985 t17825)
(.stop 159 t17985 t17826))
(.right true 193437500000000000000000000
(.stop 95 t17344 t17825)
(.stop 159 t17344 t17826)))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17986 t17825)
(.right true 212734375000000000000000000
(.stop 95 t17986 t17999)
(.stop 127 t17986 t18000)))
(.right true 193437500000000000000000000
(.stop 95 t17345 t17825)
(.left false 718750000000000000000000000
(.stop 127 t18001 t17826)
(.stop 127 t18002 t17826))))))
(.right true 163750000000000000000000000
(.stop 191 t17333 t17149)
(.left false 687500000000000000000000000
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17985 t17823)
(.stop 255 t17985 t17824))
(.right true 193437500000000000000000000
(.stop 95 t17344 t17823)
(.stop 255 t17344 t17824)))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17986 t17823)
(.right true 212734375000000000000000000
(.stop 95 t17986 t18003)
(.stop 159 t17986 t18004)))
(.right true 193437500000000000000000000
(.stop 95 t17345 t17823)
(.left true 406967773437500000000000000
(.stop 159 t18005 t17824)
(.stop 159 t18006 t17824)))))))))
(.left true 215937500000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17331 t17137)
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17331 t17205)
(.left false 687500000000000000000000000
(.stop 159 t18007 t17206)
(.stop 159 t18008 t17206)))
(.right true 193437500000000000000000000
(.stop 95 t17331 t17155)
(.left false 687500000000000000000000000
(.stop 191 t18007 t17156)
(.stop 159 t18008 t17156)))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17332 t17137)
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17332 t17205)
(.left false 687500000000000000000000000
(.left true 258652343750000000000000000
(.stop 159 t17997 t17206)
(.stop 191 t17998 t17206))
(.left true 258652343750000000000000000
(.stop 159 t17989 t17206)
(.stop 191 t17990 t17206))))
(.right true 193437500000000000000000000
(.stop 127 t17332 t17155)
(.left false 687500000000000000000000000
(.left true 258652343750000000000000000
(.stop 159 t17997 t17156)
(.stop 191 t17998 t17156))
(.left true 258652343750000000000000000
(.stop 159 t17989 t17156)
(.stop 191 t17990 t17156))))))
(.right true 163750000000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t17334 t17137)
(.stop 191 t17335 t17137))
(.right false 300125000000000000000000000
(.left false 687500000000000000000000000
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17985 t17205)
(.right true 212734375000000000000000000
(.stop 95 t17985 t18009)
(.stop 159 t17985 t18010)))
(.right true 193437500000000000000000000
(.stop 95 t17344 t17205)
(.left true 406967773437500000000000000
(.stop 159 t18011 t17206)
(.stop 127 t18012 t17206))))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17986 t17205)
(.right true 212734375000000000000000000
(.stop 127 t17986 t18009)
(.stop 159 t17986 t18010)))
(.right true 193437500000000000000000000
(.stop 127 t17345 t17205)
(.left true 406967773437500000000000000
(.stop 159 t18005 t17206)
(.stop 159 t18006 t17206)))))
(.left false 687500000000000000000000000
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17985 t17155)
(.right true 212734375000000000000000000
(.stop 127 t17985 t18013)
(.stop 159 t17985 t18014)))
(.right true 193437500000000000000000000
(.stop 127 t17344 t17155)
(.stop 319 t17344 t17156)))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17986 t17155)
(.right true 212734375000000000000000000
(.stop 127 t17986 t18013)
(.stop 159 t17986 t18014)))
(.right true 193437500000000000000000000
(.stop 127 t17345 t17155)
(.left true 406967773437500000000000000
(.stop 159 t18005 t17156)
(.stop 159 t18006 t17156))))))))))))
(.right false 514500000000000000000000000
(.left false 625000000000000000000000000
(.left true 215937500000000000000000000
(.right false 428750000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17324 t17159)
(.right true 193437500000000000000000000
(.stop 127 t17324 t17169)
(.right false 385875000000000000000000000
(.left false 562500000000000000000000000
(.stop 255 t17991 t17175)
(.stop 191 t17992 t17175))
(.left false 562500000000000000000000000
(.stop 255 t17991 t17176)
(.stop 191 t17992 t17176)))))
(.right true 163750000000000000000000000
(.stop 95 t17324 t17167)
(.right true 193437500000000000000000000
(.stop 127 t17324 t17173)
(.left false 562500000000000000000000000
(.left true 158984375000000000000000000
(.stop 159 t18015 t17174)
(.stop 319 t18016 t17174))
(.right false 471625000000000000000000000
(.stop 191 t17992 t17833)
(.stop 159 t17992 t17834))))))
(.right false 428750000000000000000000000
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17325 t17159)
(.left false 562500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17979 t17169)
(.right false 385875000000000000000000000
(.left true 258652343750000000000000000
(.stop 159 t17995 t17175)
(.stop 191 t17996 t17175))
(.left true 258652343750000000000000000
(.stop 159 t17995 t17176)
(.stop 191 t17996 t17176))))
(.right true 193437500000000000000000000
(.stop 127 t17980 t17169)
(.right false 385875000000000000000000000
(.left true 258652343750000000000000000
(.stop 159 t17993 t17175)
(.stop 191 t17994 t17175))
(.left true 258652343750000000000000000
(.stop 159 t17993 t17176)
(.stop 191 t17994 t17176))))))
(.left false 562500000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17338 t17159)
(.right true 193437500000000000000000000
(.stop 127 t17338 t17169)
(.right false 385875000000000000000000000
(.stop 191 t17338 t17175)
(.left true 340522460937500000000000000
(.stop 159 t18017 t17176)
(.stop 159 t18018 t17176)))))
(.right true 163750000000000000000000000
(.stop 95 t17339 t17159)
(.right true 193437500000000000000000000
(.stop 127 t17339 t17169)
(.right false 385875000000000000000000000
(.stop 191 t17339 t17175)
(.stop 255 t17339 t17176)))))
(.right true 163750000000000000000000000
(.stop 191 t17330 t17159)
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17340 t17169)
(.right false 385875000000000000000000000
(.stop 255 t17340 t17175)
(.stop 255 t17340 t17176)))
(.right true 193437500000000000000000000
(.stop 127 t17341 t17169)
(.right false 385875000000000000000000000
(.stop 255 t17341 t17175)
(.stop 255 t17341 t17176)))))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17325 t17167)
(.left false 562500000000000000000000000
(.left true 258652343750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17995 t17173)
(.stop 255 t17995 t17174))
(.right true 193437500000000000000000000
(.stop 127 t17996 t17173)
(.right false 471625000000000000000000000
(.stop 191 t17996 t17833)
(.stop 191 t17996 t17834))))
(.right true 193437500000000000000000000
(.stop 127 t17980 t17173)
(.left true 258652343750000000000000000
(.stop 255 t17993 t17174)
(.right false 471625000000000000000000000
(.stop 191 t17994 t17833)
(.stop 159 t17994 t17834))))))
(.left false 562500000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17338 t17167)
(.right true 193437500000000000000000000
(.stop 127 t17338 t17173)
(.right false 471625000000000000000000000
(.left true 340522460937500000000000000
(.stop 191 t18017 t17833)
(.stop 191 t18018 t17833))
(.left true 340522460937500000000000000
(.stop 191 t18017 t17834)
(.stop 191 t18018 t17834)))))
(.right true 163750000000000000000000000
(.stop 127 t17339 t17167)
(.right true 193437500000000000000000000
(.stop 127 t17339 t17173)
(.right false 471625000000000000000000000
(.left true 406967773437500000000000000
(.stop 191 t18019 t17833)
(.stop 159 t18020 t17833))
(.left true 406967773437500000000000000
(.stop 255 t18019 t17834)
(.stop 191 t18020 t17834))))))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17340 t17167)
(.right true 193437500000000000000000000
(.stop 127 t17340 t17173)
(.right false 471625000000000000000000000
(.stop 255 t17340 t17833)
(.stop 255 t17340 t17834))))
(.right true 163750000000000000000000000
(.stop 127 t17341 t17167)
(.right true 193437500000000000000000000
(.stop 159 t17341 t17173)
(.right false 471625000000000000000000000
(.left true 406967773437500000000000000
(.stop 191 t18021 t17833)
(.stop 159 t18022 t17833))
(.left true 406967773437500000000000000
(.stop 191 t18021 t17834)
(.stop 191 t18022 t17834))))))))))
(.left true 215937500000000000000000000
(.right false 428750000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17331 t17159)
(.right true 193437500000000000000000000
(.stop 127 t17331 t17169)
(.right false 385875000000000000000000000
(.left false 687500000000000000000000000
(.stop 191 t18007 t17175)
(.stop 191 t18008 t17175))
(.left false 687500000000000000000000000
(.stop 191 t18007 t17176)
(.stop 159 t18008 t17176)))))
(.right true 163750000000000000000000000
(.stop 95 t17331 t17167)
(.right true 193437500000000000000000000
(.stop 127 t17331 t17173)
(.right false 471625000000000000000000000
(.stop 319 t17331 t17833)
(.stop 191 t17331 t17834)))))
(.right false 428750000000000000000000000
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17332 t17159)
(.right true 193437500000000000000000000
(.stop 159 t17332 t17169)
(.right false 385875000000000000000000000
(.left false 687500000000000000000000000
(.left true 258652343750000000000000000
(.stop 159 t17997 t17175)
(.stop 191 t17998 t17175))
(.left true 258652343750000000000000000
(.stop 159 t17989 t17175)
(.stop 191 t17990 t17175)))
(.left false 687500000000000000000000000
(.left true 258652343750000000000000000
(.stop 159 t17997 t17176)
(.stop 191 t17998 t17176))
(.left true 258652343750000000000000000
(.stop 159 t17989 t17176)
(.stop 159 t17990 t17176))))))
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t17342 t17159)
(.stop 255 t17343 t17159))
(.left true 372558593750000000000000000
(.left false 687500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17985 t17169)
(.right false 385875000000000000000000000
(.stop 255 t17985 t17175)
(.stop 255 t17985 t17176)))
(.right true 193437500000000000000000000
(.stop 127 t17986 t17169)
(.right false 385875000000000000000000000
(.stop 255 t17986 t17175)
(.stop 191 t17986 t17176))))
(.left false 687500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17344 t17169)
(.right false 385875000000000000000000000
(.stop 255 t17344 t17175)
(.stop 191 t17344 t17176)))
(.right true 193437500000000000000000000
(.stop 159 t17345 t17169)
(.right false 385875000000000000000000000
(.stop 191 t17345 t17175)
(.stop 191 t17345 t17176)))))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17332 t17167)
(.right true 193437500000000000000000000
(.stop 159 t17332 t17173)
(.left false 687500000000000000000000000
(.left true 258652343750000000000000000
(.stop 191 t17997 t17174)
(.stop 255 t17998 t17174))
(.left true 258652343750000000000000000
(.stop 191 t17989 t17174)
(.stop 191 t17990 t17174)))))
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t17342 t17167)
(.stop 319 t17343 t17167))
(.left true 372558593750000000000000000
(.left false 687500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17985 t17173)
(.right false 471625000000000000000000000
(.stop 191 t17985 t17833)
(.stop 191 t17985 t17834)))
(.right true 193437500000000000000000000
(.stop 127 t17986 t17173)
(.stop 319 t17986 t17174)))
(.left false 687500000000000000000000000
(.right true 193437500000000000000000000
(.stop 159 t17344 t17173)
(.right false 471625000000000000000000000
(.stop 255 t17344 t17833)
(.stop 255 t17344 t17834)))
(.right true 193437500000000000000000000
(.stop 159 t17345 t17173)
(.right false 471625000000000000000000000
(.stop 191 t17345 t17833)
(.stop 191 t17345 t17834))))))))))
(.left false 625000000000000000000000000
(.left true 215937500000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17324 t17183)
(.right true 193437500000000000000000000
(.stop 127 t17324 t17225)
(.left false 562500000000000000000000000
(.stop 255 t17991 t17226)
(.stop 191 t17992 t17226))))
(.right true 163750000000000000000000000
(.stop 95 t17324 t17190)
(.left true 158984375000000000000000000
(.stop 159 t18023 t17192)
(.left false 562500000000000000000000000
(.stop 191 t18016 t17192)
(.stop 159 t18024 t17192)))))
(.left true 310859375000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17325 t17183)
(.left false 562500000000000000000000000
(.left true 258652343750000000000000000
(.stop 255 t17995 t17184)
(.right true 193437500000000000000000000
(.stop 127 t17996 t17225)
(.stop 255 t17996 t17226)))
(.left true 258652343750000000000000000
(.stop 255 t17993 t17184)
(.right true 193437500000000000000000000
(.stop 127 t17994 t17225)
(.stop 191 t17994 t17226)))))
(.left false 562500000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17979 t17190)
(.left true 258652343750000000000000000
(.stop 191 t17995 t17192)
(.right true 193437500000000000000000000
(.stop 127 t17996 t17780)
(.stop 191 t17996 t17781))))
(.right true 163750000000000000000000000
(.stop 127 t17980 t17190)
(.left true 258652343750000000000000000
(.stop 159 t17993 t17192)
(.stop 191 t17994 t17192)))))
(.right false 600250000000000000000000000
(.left false 562500000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17338 t17183)
(.right true 193437500000000000000000000
(.stop 127 t17338 t17225)
(.right false 557375000000000000000000000
(.left true 340522460937500000000000000
(.stop 159 t18017 t17782)
(.stop 191 t18018 t17782))
(.left true 340522460937500000000000000
(.stop 159 t18017 t17783)
(.stop 255 t18018 t17783)))))
(.right true 163750000000000000000000000
(.stop 127 t17339 t17183)
(.right true 193437500000000000000000000
(.stop 159 t17339 t17225)
(.left true 406967773437500000000000000
(.right false 557375000000000000000000000
(.stop 319 t18019 t17782)
(.left false 531250000000000000000000000
(.stop 191 t18025 t17783)
(.stop 159 t18026 t17783)))
(.left false 531250000000000000000000000
(.right false 557375000000000000000000000
(.stop 159 t18027 t17782)
(.stop 191 t18027 t17783))
(.stop 319 t18028 t17226))))))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17340 t17183)
(.right true 193437500000000000000000000
(.stop 127 t17340 t17225)
(.right false 557375000000000000000000000
(.stop 255 t17340 t17782)
(.stop 191 t17340 t17783))))
(.right true 163750000000000000000000000
(.stop 127 t17341 t17183)
(.right true 193437500000000000000000000
(.stop 159 t17341 t17225)
(.left true 406967773437500000000000000
(.right false 557375000000000000000000000
(.stop 191 t18021 t17782)
(.stop 191 t18021 t17783))
(.right false 557375000000000000000000000
(.stop 191 t18022 t17782)
(.stop 255 t18022 t17783)))))))
(.left false 562500000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17338 t17190)
(.right true 193437500000000000000000000
(.stop 127 t17338 t17780)
(.left true 340522460937500000000000000
(.stop 191 t18017 t17781)
(.left false 531250000000000000000000000
(.stop 191 t18029 t17781)
(.stop 159 t18030 t17781)))))
(.right true 163750000000000000000000000
(.stop 127 t17339 t17190)
(.right true 193437500000000000000000000
(.stop 191 t17339 t17780)
(.left true 406967773437500000000000000
(.left false 531250000000000000000000000
(.stop 319 t18025 t17781)
(.stop 255 t18026 t17781))
(.left false 531250000000000000000000000
(.right false 643125000000000000000000000
(.stop 255 t18027 t17784)
(.stop 255 t18027 t17785))
(.stop 319 t18028 t17781))))))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17340 t17190)
(.right true 193437500000000000000000000
(.stop 127 t17340 t17780)
(.stop 319 t17340 t17781)))
(.right true 163750000000000000000000000
(.stop 127 t17341 t17190)
(.right true 193437500000000000000000000
(.stop 159 t17341 t17780)
(.left true 406967773437500000000000000
(.stop 319 t18021 t17781)
(.left false 593750000000000000000000000
(.stop 255 t18031 t17781)
(.stop 191 t18032 t17781))))))))))
(.left true 215937500000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17331 t17183)
(.right true 193437500000000000000000000
(.stop 127 t17331 t17225)
(.left true 158984375000000000000000000
(.stop 159 t18033 t17226)
(.stop 191 t18034 t17226))))
(.right true 163750000000000000000000000
(.stop 95 t17331 t17190)
(.right true 193437500000000000000000000
(.stop 127 t17331 t17780)
(.stop 191 t17331 t17781))))
(.left true 310859375000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17332 t17183)
(.left true 258652343750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18035 t17225)
(.stop 191 t18035 t17226))
(.left false 687500000000000000000000000
(.stop 255 t17998 t17184)
(.stop 191 t17990 t17184))))
(.right true 163750000000000000000000000
(.stop 127 t17332 t17190)
(.left true 258652343750000000000000000
(.stop 191 t18035 t17192)
(.left false 687500000000000000000000000
(.stop 191 t17998 t17192)
(.stop 159 t17990 t17192)))))
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17342 t17183)
(.left false 687500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17985 t17225)
(.stop 255 t17985 t17226))
(.right true 193437500000000000000000000
(.stop 127 t17986 t17225)
(.stop 191 t17986 t17226))))
(.left false 687500000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17344 t17183)
(.right true 193437500000000000000000000
(.stop 159 t17344 t17225)
(.left true 406967773437500000000000000
(.stop 191 t18011 t17226)
(.stop 255 t18012 t17226))))
(.right true 163750000000000000000000000
(.stop 127 t17345 t17183)
(.right true 193437500000000000000000000
(.stop 159 t17345 t17225)
(.stop 255 t17345 t17226)))))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17342 t17190)
(.left false 687500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17985 t17780)
(.stop 191 t17985 t17781))
(.stop 191 t17986 t17192)))
(.left false 687500000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17344 t17190)
(.right true 193437500000000000000000000
(.stop 159 t17344 t17780)
(.left true 406967773437500000000000000
(.stop 191 t18011 t17781)
(.stop 191 t18012 t17781))))
(.right true 163750000000000000000000000
(.stop 127 t17345 t17190)
(.right true 193437500000000000000000000
(.stop 159 t17345 t17780)
(.stop 191 t17345 t17781)))))))))))
(.right false 343000000000000000000000000
(.left true 823437500000000000000000000
(.left false 625000000000000000000000000
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.right false 85750000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t17348 t17131)
(.left true 524433593750000000000000000
(.stop 95 t17350 t17131)
(.stop 95 t17351 t17131)))
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t17355 t17132)
(.stop 95 t17356 t17132))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17350 t17143)
(.stop 127 t17350 t17144))
(.stop 127 t17351 t17132))))
(.left false 562500000000000000000000000
(.left true 714277343750000000000000000
(.stop 95 t17357 t17727)
(.stop 63 t17358 t17727))
(.right false 85750000000000000000000000
(.left true 714277343750000000000000000
(.stop 95 t17353 t17131)
(.stop 63 t17354 t17131))
(.left true 714277343750000000000000000
(.stop 95 t17353 t17132)
(.stop 63 t17354 t17132)))))
(.left true 614609375000000000000000000
(.right false 257250000000000000000000000
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17355 t17134)
(.right false 214375000000000000000000000
(.stop 95 t17355 t17135)
(.stop 95 t17355 t17136)))
(.stop 95 t17356 t17133))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17350 t17134)
(.right false 214375000000000000000000000
(.stop 127 t17350 t17135)
(.stop 159 t17350 t17136)))
(.right true 163750000000000000000000000
(.stop 95 t17351 t17134)
(.stop 95 t17351 t17735))))
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17355 t17137)
(.right false 300125000000000000000000000
(.stop 127 t17355 t17141)
(.stop 191 t17355 t17142)))
(.right true 163750000000000000000000000
(.stop 95 t17356 t17137)
(.stop 95 t17356 t17138)))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17350 t17137)
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17350 t17205)
(.stop 127 t17350 t17206))
(.right true 193437500000000000000000000
(.stop 95 t17350 t17155)
(.stop 127 t17350 t17156))))
(.right true 163750000000000000000000000
(.stop 127 t17351 t17137)
(.stop 159 t17351 t17138)))))
(.right false 257250000000000000000000000
(.left false 562500000000000000000000000
(.left true 714277343750000000000000000
(.stop 95 t17357 t17133)
(.stop 63 t17358 t17133))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17353 t17134)
(.stop 95 t17353 t17735))
(.stop 95 t17354 t17133)))
(.left false 562500000000000000000000000
(.left true 714277343750000000000000000
(.stop 95 t17357 t17731)
(.stop 63 t17358 t17731))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17353 t17137)
(.stop 95 t17353 t17138))
(.stop 127 t17354 t17731))))))
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.right false 85750000000000000000000000
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17359 t17194)
(.stop 95 t17359 t17195))
(.stop 127 t17360 t17131))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17361 t17194)
(.right false 42875000000000000000000000
(.stop 95 t17361 t17982)
(.stop 95 t17361 t17984)))
(.right true 163750000000000000000000000
(.stop 95 t17362 t17194)
(.stop 95 t17362 t17195))))
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17359 t17143)
(.right false 128625000000000000000000000
(.stop 95 t17359 t17145)
(.stop 127 t17359 t17146)))
(.right true 163750000000000000000000000
(.stop 95 t17360 t17143)
(.stop 95 t17360 t17144)))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17361 t17143)
(.right false 128625000000000000000000000
(.stop 127 t17361 t17145)
(.right true 193437500000000000000000000
(.stop 95 t17361 t17977)
(.stop 127 t17361 t17978))))
(.right true 163750000000000000000000000
(.right false 128625000000000000000000000
(.stop 95 t17362 t18036)
(.stop 95 t17362 t18037))
(.right false 128625000000000000000000000
(.stop 95 t17362 t17145)
(.stop 95 t17362 t17146))))))
(.right false 85750000000000000000000000
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.stop 95 t17365 t17131)
(.stop 95 t17366 t17131))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17367 t17194)
(.stop 95 t17367 t17195))
(.right true 163750000000000000000000000
(.stop 95 t17370 t17194)
(.stop 63 t17370 t17195))))
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17365 t17143)
(.stop 95 t17365 t17144))
(.right true 163750000000000000000000000
(.stop 95 t17366 t17143)
(.stop 63 t17366 t17144)))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.right false 128625000000000000000000000
(.stop 95 t17367 t18036)
(.stop 95 t17367 t18037))
(.right false 128625000000000000000000000
(.stop 95 t17367 t17145)
(.stop 95 t17367 t17146)))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.stop 95 t17371 t17143)
(.stop 95 t17372 t17143))
(.stop 95 t17370 t17144))))))
(.left true 614609375000000000000000000
(.right false 257250000000000000000000000
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17359 t17147)
(.right true 193437500000000000000000000
(.stop 95 t17359 t17825)
(.stop 127 t17359 t17826)))
(.right true 163750000000000000000000000
(.stop 95 t17359 t17149)
(.right true 193437500000000000000000000
(.stop 95 t17359 t17823)
(.stop 127 t17359 t17824))))
(.right true 163750000000000000000000000
(.right false 214375000000000000000000000
(.stop 95 t17360 t17147)
(.stop 127 t17360 t17149))
(.right false 214375000000000000000000000
(.stop 95 t17360 t17135)
(.stop 95 t17360 t17136))))
(.right false 214375000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17361 t17147)
(.right true 193437500000000000000000000
(.stop 95 t17361 t17825)
(.stop 127 t17361 t17826)))
(.right true 163750000000000000000000000
(.stop 127 t17362 t17147)
(.stop 127 t17362 t17135)))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17361 t17149)
(.right true 193437500000000000000000000
(.stop 95 t17361 t17823)
(.stop 159 t17361 t17824)))
(.right true 163750000000000000000000000
(.stop 127 t17362 t17149)
(.stop 127 t17362 t17136)))))
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17359 t17137)
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17359 t17205)
(.stop 159 t17359 t17206))
(.right true 193437500000000000000000000
(.stop 127 t17359 t17155)
(.stop 159 t17359 t17156))))
(.right true 163750000000000000000000000
(.right false 300125000000000000000000000
(.stop 127 t17360 t18038)
(.stop 159 t17360 t18039))
(.right false 300125000000000000000000000
(.stop 127 t17360 t17141)
(.stop 127 t17360 t17142))))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17361 t17137)
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17361 t17205)
(.stop 191 t17361 t17206))
(.right true 193437500000000000000000000
(.stop 127 t17361 t17155)
(.stop 191 t17361 t17156))))
(.right true 163750000000000000000000000
(.right false 300125000000000000000000000
(.stop 159 t17362 t18038)
(.stop 191 t17362 t18039))
(.right false 300125000000000000000000000
(.stop 159 t17362 t17141)
(.stop 159 t17362 t17142))))))
(.right false 257250000000000000000000000
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17365 t17134)
(.stop 127 t17365 t17735))
(.right true 163750000000000000000000000
(.stop 95 t17366 t17134)
(.stop 95 t17366 t17735)))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.right false 214375000000000000000000000
(.stop 127 t17367 t17147)
(.stop 159 t17367 t17149))
(.right false 214375000000000000000000000
(.stop 95 t17367 t17135)
(.stop 95 t17367 t17136)))
(.right true 163750000000000000000000000
(.right false 214375000000000000000000000
(.stop 127 t17370 t17147)
(.stop 191 t17370 t17149))
(.stop 95 t17370 t17735))))
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t17387 t17137)
(.stop 127 t17388 t17137))
(.right false 300125000000000000000000000
(.stop 95 t17365 t17141)
(.stop 95 t17365 t17142)))
(.right true 163750000000000000000000000
(.stop 191 t17366 t17137)
(.stop 95 t17366 t17138)))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.right false 300125000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t17385 t18038)
(.stop 127 t17386 t18038))
(.left true 663256835937500000000000000
(.stop 159 t17385 t18039)
(.stop 159 t17386 t18039)))
(.right false 300125000000000000000000000
(.stop 127 t17367 t17141)
(.stop 127 t17367 t17142)))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.left false 718750000000000000000000000
(.stop 95 t17391 t17137)
(.stop 127 t17392 t17137))
(.stop 127 t17372 t17137))
(.stop 127 t17370 t17138))))))))
(.left false 625000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 562500000000000000000000000
(.stop 63 t17443 t17727)
(.stop 95 t17444 t17727))
(.left false 562500000000000000000000000
(.left true 942089843750000000000000000
(.stop 63 t17448 t17800)
(.stop 47 t17449 t17800))
(.left true 942089843750000000000000000
(.right false 257250000000000000000000000
(.stop 63 t17445 t17133)
(.stop 63 t17445 t17731))
(.stop 47 t17446 t17800))))
(.right false 171500000000000000000000000
(.stop 47 t17447 t17727)
(.stop 47 t17447 t17800)))
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 687500000000000000000000000
(.left true 942089843750000000000000000
(.stop 95 t17450 t17727)
(.stop 47 t17451 t17727))
(.left true 942089843750000000000000000
(.right false 85750000000000000000000000
(.stop 95 t17452 t17131)
(.stop 95 t17452 t17132))
(.stop 63 t17453 t17727)))
(.left false 687500000000000000000000000
(.right false 257250000000000000000000000
(.left true 942089843750000000000000000
(.stop 63 t17450 t17133)
(.stop 47 t17451 t17133))
(.left true 942089843750000000000000000
(.stop 95 t17450 t17731)
(.stop 47 t17451 t17731)))
(.right false 257250000000000000000000000
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17452 t17134)
(.stop 63 t17452 t17735))
(.stop 63 t17453 t17133))
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17452 t17137)
(.stop 63 t17452 t17138))
(.stop 63 t17453 t17731)))))
(.right false 171500000000000000000000000
(.stop 63 t18040 t17727)
(.left false 687500000000000000000000000
(.stop 47 t17454 t17800)
(.stop 47 t17455 t17800))))))
(.left true 823437500000000000000000000
(.left false 625000000000000000000000000
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.right false 428750000000000000000000000
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17355 t17159)
(.right true 193437500000000000000000000
(.stop 127 t17355 t17169)
(.right false 385875000000000000000000000
(.stop 127 t17355 t17175)
(.stop 159 t17355 t17176))))
(.right true 163750000000000000000000000
(.stop 127 t17356 t17159)
(.stop 127 t17356 t17160)))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17350 t17159)
(.right true 193437500000000000000000000
(.stop 127 t17350 t17169)
(.right false 385875000000000000000000000
(.stop 159 t17350 t17175)
(.stop 191 t17350 t17176))))
(.right true 163750000000000000000000000
(.stop 191 t17351 t17159)
(.right true 193437500000000000000000000
(.stop 127 t17351 t17169)
(.stop 127 t17351 t17170)))))
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17355 t17167)
(.right true 193437500000000000000000000
(.stop 127 t17355 t17173)
(.left true 482905273437500000000000000
(.right false 471625000000000000000000000
(.stop 159 t18041 t17833)
(.stop 191 t18041 t17834))
(.stop 159 t18042 t17174))))
(.right true 163750000000000000000000000
(.stop 159 t17356 t17167)
(.left true 568334960937500000000000000
(.stop 159 t17399 t17168)
(.stop 95 t17400 t17168))))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 159 t17350 t17167)
(.right true 193437500000000000000000000
(.stop 159 t17350 t17173)
(.left true 482905273437500000000000000
(.right false 471625000000000000000000000
(.stop 159 t18043 t17833)
(.stop 159 t18043 t17834))
(.stop 255 t18044 t17174))))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t17393 t17167)
(.stop 159 t17394 t17167))
(.left true 568334960937500000000000000
(.stop 255 t17393 t17168)
(.stop 159 t17394 t17168))))))
(.left false 562500000000000000000000000
(.right false 428750000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17357 t17159)
(.stop 95 t17357 t17160))
(.stop 95 t17358 t17166))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17357 t17167)
(.stop 127 t17357 t17168))
(.stop 95 t17358 t17162)))
(.right false 428750000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 159 t17353 t17159)
(.stop 127 t17353 t17160))
(.right true 163750000000000000000000000
(.stop 95 t17354 t17159)
(.stop 95 t17354 t17160)))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t17397 t17167)
(.stop 127 t17398 t17167))
(.left true 663256835937500000000000000
(.stop 127 t17397 t17168)
(.stop 95 t17398 t17168)))
(.right true 163750000000000000000000000
(.stop 159 t17354 t17167)
(.stop 95 t17354 t17168))))))
(.left true 614609375000000000000000000
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t17355 t17183)
(.left true 482905273437500000000000000
(.right true 193437500000000000000000000
(.stop 127 t18041 t17225)
(.left false 531250000000000000000000000
(.right false 557375000000000000000000000
(.stop 159 t18045 t17782)
(.stop 159 t18045 t17783))
(.stop 255 t18046 t17226)))
(.right true 193437500000000000000000000
(.stop 127 t18042 t17225)
(.left false 531250000000000000000000000
(.stop 191 t18047 t17226)
(.stop 191 t18048 t17226)))))
(.right true 163750000000000000000000000
(.stop 191 t17355 t17190)
(.left true 482905273437500000000000000
(.right true 193437500000000000000000000
(.stop 159 t18041 t17780)
(.left false 531250000000000000000000000
(.right false 643125000000000000000000000
(.stop 191 t18045 t17784)
(.stop 255 t18045 t17785))
(.stop 359 t18046 t17781)))
(.left false 531250000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18047 t17780)
(.right false 643125000000000000000000000
(.stop 159 t18047 t17784)
(.stop 191 t18047 t17785)))
(.right true 193437500000000000000000000
(.stop 127 t18048 t17780)
(.stop 255 t18048 t17781))))))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 255 t17356 t17183)
(.left true 568334960937500000000000000
(.left false 531250000000000000000000000
(.stop 127 t18049 t17184)
(.stop 159 t18050 t17184))
(.stop 127 t17400 t17184)))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t17399 t17190)
(.stop 159 t17400 t17190))
(.left true 568334960937500000000000000
(.left false 531250000000000000000000000
(.stop 255 t18049 t17192)
(.stop 255 t18050 t17192))
(.stop 159 t17400 t17192)))))
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 191 t17350 t17183)
(.right true 193437500000000000000000000
(.stop 255 t17350 t17225)
(.left true 482905273437500000000000000
(.right false 557375000000000000000000000
(.stop 191 t18043 t17782)
(.stop 255 t18043 t17783))
(.left false 593750000000000000000000000
(.stop 159 t18051 t17226)
(.stop 159 t18052 t17226)))))
(.right true 163750000000000000000000000
(.stop 255 t17350 t17190)
(.left true 482905273437500000000000000
(.right true 193437500000000000000000000
(.stop 159 t18043 t17780)
(.left false 593750000000000000000000000
(.stop 255 t18053 t17781)
(.stop 191 t18054 t17781)))
(.right true 193437500000000000000000000
(.stop 191 t18044 t17780)
(.left false 593750000000000000000000000
(.stop 191 t18051 t17781)
(.stop 159 t18052 t17781))))))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t17393 t17183)
(.stop 191 t17394 t17183))
(.left true 568334960937500000000000000
(.right true 193437500000000000000000000
(.stop 127 t17393 t17225)
(.stop 191 t17393 t17226))
(.stop 191 t17394 t17184)))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t17393 t17190)
(.stop 255 t17394 t17190))
(.left true 568334960937500000000000000
(.right true 193437500000000000000000000
(.stop 159 t17393 t17780)
(.stop 319 t17393 t17781))
(.left false 593750000000000000000000000
(.stop 159 t17405 t17192)
(.stop 159 t17406 t17192)))))))
(.left false 562500000000000000000000000
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t17357 t17183)
(.stop 159 t17357 t17184))
(.left true 663256835937500000000000000
(.right true 163750000000000000000000000
(.stop 159 t17409 t17190)
(.stop 159 t17409 t17192))
(.right true 163750000000000000000000000
(.stop 127 t17410 t17190)
(.stop 95 t17410 t17192))))
(.right false 600250000000000000000000000
(.stop 159 t17358 t17179)
(.left true 767670898437500000000000000
(.stop 127 t18055 t17180)
(.stop 95 t18056 t17180))))
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 191 t17397 t17183)
(.stop 191 t17398 t17183))
(.left true 663256835937500000000000000
(.stop 159 t17397 t17184)
(.stop 127 t17398 t17184)))
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.left false 593750000000000000000000000
(.stop 159 t17411 t17190)
(.stop 159 t17412 t17190))
(.left false 593750000000000000000000000
(.stop 127 t17413 t17190)
(.stop 159 t17414 t17190)))
(.left true 663256835937500000000000000
(.stop 255 t17397 t17192)
(.stop 159 t17398 t17192))))
(.right false 600250000000000000000000000
(.left true 767670898437500000000000000
(.right true 163750000000000000000000000
(.stop 127 t17415 t17183)
(.stop 95 t17415 t17184))
(.stop 127 t17416 t17179))
(.left true 767670898437500000000000000
(.right true 163750000000000000000000000
(.stop 159 t17415 t17190)
(.stop 95 t17415 t17192))
(.stop 159 t17416 t17180)))))))
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.right false 428750000000000000000000000
(.left true 524433593750000000000000000
(.left false 687500000000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t17359 t17159)
(.right true 193437500000000000000000000
(.stop 159 t17359 t17169)
(.right false 385875000000000000000000000
(.stop 159 t17359 t17175)
(.stop 191 t17359 t17176))))
(.right true 163750000000000000000000000
(.stop 159 t17361 t17159)
(.right true 193437500000000000000000000
(.stop 159 t17361 t17169)
(.right false 385875000000000000000000000
(.stop 191 t17361 t17175)
(.stop 159 t17361 t17176)))))
(.left false 687500000000000000000000000
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t17377 t17159)
(.stop 159 t17378 t17159))
(.right true 193437500000000000000000000
(.stop 159 t17360 t17169)
(.stop 159 t17360 t17170)))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t17380 t17159)
(.stop 255 t17382 t17159))
(.right true 193437500000000000000000000
(.stop 255 t17362 t17169)
(.stop 159 t17362 t17170)))))
(.left true 524433593750000000000000000
(.left false 687500000000000000000000000
(.right true 163750000000000000000000000
(.stop 191 t17359 t17167)
(.right true 193437500000000000000000000
(.stop 191 t17359 t17173)
(.right false 471625000000000000000000000
(.stop 191 t17359 t17833)
(.stop 191 t17359 t17834))))
(.right true 163750000000000000000000000
(.stop 159 t17361 t17167)
(.right true 193437500000000000000000000
(.stop 191 t17361 t17173)
(.right false 471625000000000000000000000
(.stop 159 t17361 t17833)
(.stop 159 t17361 t17834)))))
(.left false 687500000000000000000000000
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t17377 t17167)
(.stop 191 t17378 t17167))
(.right true 193437500000000000000000000
(.stop 255 t17360 t17173)
(.stop 255 t17360 t17174)))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t17380 t17167)
(.stop 255 t17382 t17167))
(.right true 193437500000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t17380 t17173)
(.stop 159 t17382 t17173))
(.stop 191 t17362 t17174))))))
(.right false 428750000000000000000000000
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 191 t17387 t17159)
(.stop 191 t17388 t17159))
(.left true 663256835937500000000000000
(.stop 127 t17387 t17160)
(.stop 127 t17388 t17160)))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.stop 159 t17429 t17159)
(.stop 95 t17430 t17159))
(.stop 95 t17366 t17160)))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.left false 718750000000000000000000000
(.stop 159 t17433 t17159)
(.stop 191 t17434 t17159))
(.left false 718750000000000000000000000
(.stop 159 t17389 t17159)
(.stop 191 t17390 t17159)))
(.right true 193437500000000000000000000
(.stop 191 t17367 t17169)
(.stop 127 t17367 t17170)))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.left false 718750000000000000000000000
(.stop 127 t17391 t17159)
(.stop 159 t17392 t17159))
(.stop 159 t17372 t17159))
(.stop 255 t17370 t17160))))
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.left false 656250000000000000000000000
(.stop 159 t17425 t17167)
(.stop 159 t17426 t17167))
(.left false 656250000000000000000000000
(.stop 127 t17427 t17167)
(.stop 159 t17428 t17167)))
(.left true 663256835937500000000000000
(.stop 191 t17387 t17168)
(.stop 159 t17388 t17168)))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.stop 191 t17429 t17167)
(.stop 127 t17430 t17167))
(.stop 127 t17366 t17168)))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.left false 718750000000000000000000000
(.stop 191 t17433 t17167)
(.stop 255 t17434 t17167))
(.left false 718750000000000000000000000
(.stop 191 t17389 t17167)
(.stop 191 t17390 t17167)))
(.left true 663256835937500000000000000
(.right true 193437500000000000000000000
(.stop 159 t17385 t17173)
(.stop 127 t17385 t17174))
(.stop 191 t17386 t17168)))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.left false 718750000000000000000000000
(.stop 159 t17391 t17167)
(.stop 191 t17392 t17167))
(.stop 191 t17372 t17167))
(.left true 767670898437500000000000000
(.stop 127 t17371 t17168)
(.stop 95 t17372 t17168)))))))
(.left true 614609375000000000000000000
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.left false 687500000000000000000000000
(.right true 163750000000000000000000000
(.stop 191 t17359 t17183)
(.right true 193437500000000000000000000
(.stop 255 t17359 t17225)
(.left true 482905273437500000000000000
(.stop 255 t18057 t17226)
(.stop 191 t18058 t17226))))
(.right true 163750000000000000000000000
(.stop 191 t17361 t17183)
(.right true 193437500000000000000000000
(.stop 191 t17361 t17225)
(.stop 255 t17361 t17226))))
(.left false 687500000000000000000000000
(.right true 163750000000000000000000000
(.stop 255 t17359 t17190)
(.right true 193437500000000000000000000
(.stop 319 t17359 t17780)
(.left true 482905273437500000000000000
(.stop 255 t18057 t17781)
(.stop 255 t18058 t17781))))
(.right true 163750000000000000000000000
(.stop 191 t17361 t17190)
(.right true 193437500000000000000000000
(.stop 255 t17361 t17780)
(.stop 319 t17361 t17781)))))
(.left false 687500000000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 191 t17377 t17183)
(.stop 255 t17378 t17183))
(.left true 568334960937500000000000000
(.right true 193437500000000000000000000
(.stop 159 t17377 t17225)
(.stop 159 t17377 t17226))
(.right true 193437500000000000000000000
(.stop 159 t17378 t17225)
(.stop 127 t17378 t17226))))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 191 t17377 t17190)
(.left false 656250000000000000000000000
(.stop 191 t17437 t17190)
(.stop 191 t17438 t17190)))
(.left true 568334960937500000000000000
(.right true 193437500000000000000000000
(.stop 191 t17377 t17780)
(.stop 191 t17377 t17781))
(.right true 193437500000000000000000000
(.stop 191 t17378 t17780)
(.stop 159 t17378 t17781)))))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 191 t17380 t17183)
(.stop 359 t17382 t17183))
(.right true 193437500000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t17380 t17225)
(.stop 191 t17382 t17225))
(.stop 191 t17362 t17226)))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 191 t17380 t17190)
(.left false 718750000000000000000000000
(.stop 191 t17439 t17190)
(.stop 191 t17440 t17190)))
(.left true 568334960937500000000000000
(.stop 255 t17380 t17192)
(.right true 193437500000000000000000000
(.stop 255 t17382 t17780)
(.stop 159 t17382 t17781)))))))
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.left false 656250000000000000000000000
(.stop 159 t17425 t17183)
(.stop 191 t17426 t17183))
(.left false 656250000000000000000000000
(.stop 159 t17427 t17183)
(.stop 191 t17428 t17183)))
(.left true 663256835937500000000000000
(.stop 255 t17387 t17184)
(.stop 191 t17388 t17184)))
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.left false 656250000000000000000000000
(.stop 191 t17425 t17190)
(.stop 255 t17426 t17190))
(.left false 656250000000000000000000000
(.stop 191 t17427 t17190)
(.stop 191 t17428 t17190)))
(.left true 663256835937500000000000000
(.left false 656250000000000000000000000
(.stop 159 t17425 t17192)
(.stop 191 t17426 t17192))
(.stop 255 t17388 t17192))))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.left false 656250000000000000000000000
(.stop 127 t17431 t17183)
(.stop 159 t17432 t17183))
(.stop 159 t17430 t17183))
(.stop 191 t17366 t17184))
(.left true 767670898437500000000000000
(.right true 163750000000000000000000000
(.left false 656250000000000000000000000
(.stop 159 t17431 t17190)
(.stop 191 t17432 t17190))
(.stop 159 t17429 t17192))
(.right true 163750000000000000000000000
(.stop 159 t17430 t17190)
(.stop 95 t17430 t17192)))))
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.left false 718750000000000000000000000
(.stop 255 t17433 t17183)
(.stop 255 t17434 t17183))
(.left false 718750000000000000000000000
(.stop 191 t17389 t17183)
(.stop 255 t17390 t17183)))
(.left true 663256835937500000000000000
(.right true 193437500000000000000000000
(.stop 191 t17385 t17225)
(.stop 127 t17385 t17226))
(.right true 193437500000000000000000000
(.stop 159 t17386 t17225)
(.stop 95 t17386 t17226))))
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.left false 718750000000000000000000000
(.stop 319 t17433 t17190)
(.stop 319 t17434 t17190))
(.left false 718750000000000000000000000
(.stop 255 t17389 t17190)
(.stop 319 t17390 t17190)))
(.left true 663256835937500000000000000
(.right true 193437500000000000000000000
(.stop 191 t17385 t17780)
(.stop 159 t17385 t17781))
(.left false 718750000000000000000000000
(.stop 159 t17389 t17192)
(.stop 191 t17390 t17192)))))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.left false 718750000000000000000000000
(.stop 191 t17391 t17183)
(.stop 191 t17392 t17183))
(.stop 319 t17372 t17183))
(.left true 767670898437500000000000000
(.stop 159 t17371 t17184)
(.stop 95 t17372 t17184)))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.left false 718750000000000000000000000
(.stop 255 t17391 t17190)
(.stop 255 t17392 t17190))
(.left false 718750000000000000000000000
(.stop 159 t17435 t17190)
(.stop 159 t17436 t17190)))
(.left true 767670898437500000000000000
(.stop 159 t17371 t17192)
(.stop 127 t17372 t17192)))))))))
(.left false 625000000000000000000000000
(.right false 514500000000000000000000000
(.left true 1070234375000000000000000000
(.left false 562500000000000000000000000
(.left true 942089843750000000000000000
(.stop 63 t17448 t17802)
(.stop 47 t17449 t17802))
(.left true 942089843750000000000000000
(.right false 428750000000000000000000000
(.stop 63 t17445 t17166)
(.stop 95 t17445 t17162))
(.stop 63 t17446 t17802)))
(.stop 47 t17447 t17802))
(.left true 1070234375000000000000000000
(.left false 562500000000000000000000000
(.left true 942089843750000000000000000
(.stop 95 t17448 t17807)
(.stop 47 t17449 t17807))
(.left true 942089843750000000000000000
(.right false 600250000000000000000000000
(.stop 95 t17445 t17179)
(.stop 95 t17445 t17180))
(.stop 63 t17446 t17807)))
(.stop 63 t17447 t17807)))
(.right false 514500000000000000000000000
(.left true 1070234375000000000000000000
(.left false 687500000000000000000000000
(.left true 942089843750000000000000000
(.right false 428750000000000000000000000
(.stop 95 t17450 t17166)
(.stop 127 t17450 t17162))
(.stop 63 t17451 t17802))
(.left true 942089843750000000000000000
(.right false 428750000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17452 t17159)
(.stop 95 t17452 t17160))
(.right true 163750000000000000000000000
(.stop 159 t17452 t17167)
(.stop 95 t17452 t17168)))
(.stop 127 t17453 t17802)))
(.left false 687500000000000000000000000
(.stop 47 t17454 t17802)
(.stop 63 t17455 t17802)))
(.left true 1070234375000000000000000000
(.left false 687500000000000000000000000
(.left true 942089843750000000000000000
(.right false 600250000000000000000000000
(.stop 159 t17450 t17179)
(.left true 881577148437500000000000000
(.stop 127 t18059 t17180)
(.stop 95 t18060 t17180)))
(.stop 95 t17451 t17807))
(.left true 942089843750000000000000000
(.right false 600250000000000000000000000
(.left true 881577148437500000000000000
(.right true 163750000000000000000000000
(.stop 127 t17456 t17183)
(.stop 95 t17456 t17184))
(.stop 95 t17457 t17179))
(.left true 881577148437500000000000000
(.right true 163750000000000000000000000
(.stop 127 t17456 t17190)
(.stop 95 t17456 t17192))
(.stop 95 t17457 t17180)))
(.stop 127 t17453 t17807)))
(.left false 687500000000000000000000000
(.stop 47 t17454 t17807)
(.stop 63 t17455 t17807))))))))
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.right false 171500000000000000000000000
(.left false 875000000000000000000000000
(.right false 85750000000000000000000000
(.left true 215937500000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17458 t17194)
(.right false 42875000000000000000000000
(.stop 95 t17458 t17982)
(.stop 95 t17458 t17984)))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17459 t17194)
(.right false 42875000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t18061 t17982)
(.stop 95 t18062 t17982))
(.left false 812500000000000000000000000
(.stop 159 t18061 t17984)
(.right true 193437500000000000000000000
(.stop 95 t18062 t18063)
(.stop 95 t18062 t18064)))))
(.right true 163750000000000000000000000
(.stop 127 t17460 t17194)
(.left false 812500000000000000000000000
(.left true 372558593750000000000000000
(.right false 42875000000000000000000000
(.stop 95 t18065 t17982)
(.stop 127 t18065 t17984))
(.right false 42875000000000000000000000
(.stop 95 t18066 t17982)
(.stop 127 t18066 t17984)))
(.right false 42875000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t18067 t17982)
(.stop 127 t18068 t17982))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18067 t18063)
(.stop 95 t18067 t18064))
(.right true 193437500000000000000000000
(.stop 95 t18068 t18063)
(.stop 95 t18068 t18064))))))))
(.left true 215937500000000000000000000
(.right false 128625000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17458 t18036)
(.stop 127 t17458 t17145))
(.right true 163750000000000000000000000
(.stop 95 t17458 t18037)
(.right true 193437500000000000000000000
(.stop 95 t17458 t17977)
(.stop 127 t17458 t17978))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17459 t17143)
(.right false 128625000000000000000000000
(.left false 812500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18061 t17987)
(.stop 127 t18061 t17988))
(.right true 193437500000000000000000000
(.stop 95 t18062 t17987)
(.stop 127 t18062 t17988)))
(.left false 812500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18061 t17977)
(.left true 258652343750000000000000000
(.stop 95 t18069 t17978)
(.stop 127 t18070 t17978)))
(.right true 193437500000000000000000000
(.stop 95 t18062 t17977)
(.left true 258652343750000000000000000
(.stop 95 t18071 t17978)
(.stop 127 t18072 t17978))))))
(.right true 163750000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t17461 t17143)
(.stop 127 t17462 t17143))
(.right false 128625000000000000000000000
(.left false 812500000000000000000000000
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18065 t17987)
(.stop 127 t18065 t17988))
(.right true 193437500000000000000000000
(.stop 95 t18066 t17987)
(.stop 127 t18066 t17988)))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18067 t17987)
(.stop 127 t18067 t17988))
(.right true 193437500000000000000000000
(.stop 95 t18068 t17987)
(.stop 127 t18068 t17988))))
(.left false 812500000000000000000000000
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18065 t17977)
(.stop 191 t18065 t17978))
(.right true 193437500000000000000000000
(.stop 95 t18066 t17977)
(.left false 781250000000000000000000000
(.stop 127 t18073 t17978)
(.stop 127 t18074 t17978))))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18067 t17977)
(.right false 150062500000000000000000000
(.stop 127 t18067 t18075)
(.stop 127 t18067 t18076)))
(.right true 193437500000000000000000000
(.stop 95 t18068 t17977)
(.left false 843750000000000000000000000
(.stop 127 t18077 t17978)
(.stop 127 t18078 t17978))))))))))
(.right false 85750000000000000000000000
(.left true 215937500000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17463 t17194)
(.right false 42875000000000000000000000
(.stop 95 t17463 t17982)
(.stop 95 t17463 t17984)))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17464 t17194)
(.right false 42875000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t18079 t17982)
(.stop 95 t18080 t17982))
(.left false 937500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18079 t18063)
(.stop 95 t18079 t18064))
(.right true 193437500000000000000000000
(.stop 95 t18080 t18063)
(.stop 95 t18080 t18064)))))
(.left false 937500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17466 t17194)
(.right false 42875000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t18081 t17982)
(.right true 193437500000000000000000000
(.stop 95 t18082 t18083)
(.stop 95 t18082 t18084)))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18081 t18063)
(.stop 95 t18081 t18064))
(.right true 193437500000000000000000000
(.stop 95 t18082 t18063)
(.stop 95 t18082 t18064)))))
(.right true 163750000000000000000000000
(.stop 95 t17467 t17194)
(.right false 42875000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t18085 t17982)
(.right true 193437500000000000000000000
(.stop 95 t18086 t18083)
(.stop 95 t18086 t18084)))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18085 t18063)
(.stop 95 t18085 t18064))
(.right true 193437500000000000000000000
(.stop 95 t18086 t18063)
(.stop 127 t18086 t18064))))))))
(.left true 215937500000000000000000000
(.right false 128625000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17463 t18036)
(.stop 127 t17463 t17145))
(.right true 163750000000000000000000000
(.stop 95 t17463 t18037)
(.right true 193437500000000000000000000
(.stop 95 t17463 t17977)
(.stop 95 t17463 t17978))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17464 t17143)
(.right false 128625000000000000000000000
(.left false 937500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18079 t17987)
(.stop 127 t18079 t17988))
(.right true 193437500000000000000000000
(.stop 95 t18080 t17987)
(.stop 95 t18080 t17988)))
(.left false 937500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18079 t17977)
(.stop 159 t18079 t17978))
(.right true 193437500000000000000000000
(.stop 95 t18080 t17977)
(.stop 127 t18080 t17978)))))
(.right true 163750000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t17466 t17143)
(.stop 127 t17467 t17143))
(.right false 128625000000000000000000000
(.left false 937500000000000000000000000
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18081 t17987)
(.stop 127 t18081 t17988))
(.right true 193437500000000000000000000
(.stop 95 t18082 t17987)
(.left false 906250000000000000000000000
(.stop 127 t18087 t17988)
(.stop 127 t18088 t17988))))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18085 t17987)
(.stop 127 t18085 t17988))
(.right true 193437500000000000000000000
(.stop 95 t18086 t17987)
(.left false 968750000000000000000000000
(.stop 127 t18089 t17988)
(.stop 127 t18090 t17988)))))
(.left false 937500000000000000000000000
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18081 t17977)
(.right false 150062500000000000000000000
(.stop 127 t18081 t18075)
(.stop 127 t18081 t18076)))
(.right true 193437500000000000000000000
(.stop 95 t18082 t17977)
(.left false 906250000000000000000000000
(.stop 127 t18087 t17978)
(.stop 127 t18088 t17978))))
(.right true 193437500000000000000000000
(.stop 127 t17467 t17977)
(.left true 372558593750000000000000000
(.stop 159 t18085 t17978)
(.left false 968750000000000000000000000
(.stop 127 t18089 t17978)
(.stop 127 t18090 t17978)))))))))))
(.right false 257250000000000000000000000
(.left false 875000000000000000000000000
(.left true 215937500000000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17458 t17147)
(.right true 193437500000000000000000000
(.stop 95 t17458 t17825)
(.stop 127 t17458 t17826)))
(.right true 163750000000000000000000000
(.stop 95 t17458 t17149)
(.right true 193437500000000000000000000
(.stop 95 t17458 t17823)
(.stop 159 t17458 t17824))))
(.left true 310859375000000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17459 t17147)
(.right true 193437500000000000000000000
(.stop 95 t17459 t17825)
(.left false 812500000000000000000000000
(.left true 258652343750000000000000000
(.stop 127 t18069 t17826)
(.stop 127 t18070 t17826))
(.left true 258652343750000000000000000
(.stop 127 t18071 t17826)
(.stop 127 t18072 t17826)))))
(.right true 163750000000000000000000000
(.stop 95 t17459 t17149)
(.right true 193437500000000000000000000
(.stop 95 t17459 t17823)
(.left false 812500000000000000000000000
(.left true 258652343750000000000000000
(.stop 127 t18069 t17824)
(.stop 159 t18070 t17824))
(.left true 258652343750000000000000000
(.stop 127 t18071 t17824)
(.stop 159 t18072 t17824))))))
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t17460 t17147)
(.left false 812500000000000000000000000
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18065 t17825)
(.right true 212734375000000000000000000
(.stop 95 t18065 t17999)
(.stop 127 t18065 t18000)))
(.right true 193437500000000000000000000
(.stop 95 t18066 t17825)
(.left false 781250000000000000000000000
(.stop 127 t18073 t17826)
(.stop 127 t18074 t17826))))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18067 t17825)
(.right false 192937500000000000000000000
(.stop 127 t18067 t18091)
(.stop 159 t18067 t18092)))
(.right true 193437500000000000000000000
(.stop 95 t18068 t17825)
(.left false 843750000000000000000000000
(.stop 159 t18077 t17826)
(.stop 159 t18078 t17826))))))
(.right true 163750000000000000000000000
(.stop 159 t17460 t17149)
(.left false 812500000000000000000000000
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18065 t17823)
(.right true 212734375000000000000000000
(.stop 95 t18065 t18003)
(.stop 159 t18065 t18004)))
(.right true 193437500000000000000000000
(.stop 95 t18066 t17823)
(.left true 406967773437500000000000000
(.stop 191 t18093 t17824)
(.stop 159 t18094 t17824))))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18067 t17823)
(.right true 212734375000000000000000000
(.stop 95 t18067 t18003)
(.stop 159 t18067 t18004)))
(.right true 193437500000000000000000000
(.stop 127 t18068 t17823)
(.left false 843750000000000000000000000
(.stop 191 t18077 t17824)
(.stop 159 t18078 t17824)))))))))
(.left true 215937500000000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17463 t17147)
(.right true 193437500000000000000000000
(.stop 95 t17463 t17825)
(.stop 127 t17463 t17826)))
(.right true 163750000000000000000000000
(.stop 95 t17463 t17149)
(.right true 193437500000000000000000000
(.stop 95 t17463 t17823)
(.stop 159 t17463 t17824))))
(.right false 214375000000000000000000000
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17464 t17147)
(.right true 193437500000000000000000000
(.stop 95 t17464 t17825)
(.left false 937500000000000000000000000
(.left true 258652343750000000000000000
(.stop 127 t18095 t17826)
(.stop 127 t18096 t17826))
(.stop 159 t18080 t17826))))
(.right true 163750000000000000000000000
(.stop 127 t17465 t17147)
(.left false 937500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17466 t17825)
(.left true 372558593750000000000000000
(.right false 192937500000000000000000000
(.stop 127 t18081 t18091)
(.stop 159 t18081 t18092))
(.left false 906250000000000000000000000
(.stop 159 t18087 t17826)
(.stop 159 t18088 t17826))))
(.right true 193437500000000000000000000
(.stop 127 t17467 t17825)
(.left true 372558593750000000000000000
(.stop 255 t18085 t17826)
(.left false 968750000000000000000000000
(.stop 159 t18089 t17826)
(.stop 127 t18090 t17826)))))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17464 t17149)
(.right true 193437500000000000000000000
(.stop 95 t17464 t17823)
(.left false 937500000000000000000000000
(.left true 258652343750000000000000000
(.stop 127 t18095 t17824)
(.stop 159 t18096 t17824))
(.stop 191 t18080 t17824))))
(.right true 163750000000000000000000000
(.stop 159 t17465 t17149)
(.left false 937500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17466 t17823)
(.left true 372558593750000000000000000
(.right true 212734375000000000000000000
(.stop 95 t18081 t18003)
(.stop 159 t18081 t18004))
(.left false 906250000000000000000000000
(.stop 159 t18087 t17824)
(.stop 159 t18088 t17824))))
(.right true 193437500000000000000000000
(.stop 127 t17467 t17823)
(.left true 372558593750000000000000000
(.stop 191 t18085 t17824)
(.left false 968750000000000000000000000
(.stop 159 t18089 t17824)
(.stop 159 t18090 t17824))))))))))
(.left false 875000000000000000000000000
(.left true 215937500000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17458 t17137)
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17458 t17205)
(.stop 255 t17458 t17206))
(.right true 193437500000000000000000000
(.stop 95 t17458 t17155)
(.stop 319 t17458 t17156))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17459 t17137)
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17459 t17205)
(.left false 812500000000000000000000000
(.left true 258652343750000000000000000
(.stop 159 t18069 t17206)
(.stop 191 t18070 t17206))
(.left true 258652343750000000000000000
(.stop 127 t18071 t17206)
(.stop 159 t18072 t17206))))
(.right true 193437500000000000000000000
(.stop 127 t17459 t17155)
(.left false 812500000000000000000000000
(.left true 258652343750000000000000000
(.stop 159 t18069 t17156)
(.stop 191 t18070 t17156))
(.left true 258652343750000000000000000
(.stop 159 t18071 t17156)
(.stop 159 t18072 t17156))))))
(.right true 163750000000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t17461 t17137)
(.stop 159 t17462 t17137))
(.right false 300125000000000000000000000
(.left false 812500000000000000000000000
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18065 t17205)
(.right true 212734375000000000000000000
(.stop 127 t18065 t18009)
(.stop 159 t18065 t18010)))
(.right true 193437500000000000000000000
(.stop 127 t18066 t17205)
(.left true 406967773437500000000000000
(.stop 191 t18093 t17206)
(.stop 191 t18094 t17206))))
(.right true 193437500000000000000000000
(.stop 127 t17462 t17205)
(.left true 372558593750000000000000000
(.right true 212734375000000000000000000
(.stop 127 t18067 t18009)
(.stop 159 t18067 t18010))
(.right true 212734375000000000000000000
(.stop 127 t18068 t18009)
(.stop 159 t18068 t18010)))))
(.left false 812500000000000000000000000
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18065 t17155)
(.stop 255 t18065 t17156))
(.right true 193437500000000000000000000
(.stop 127 t18066 t17155)
(.stop 255 t18066 t17156)))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18067 t17155)
(.stop 191 t18067 t17156))
(.right true 193437500000000000000000000
(.stop 127 t18068 t17155)
(.stop 191 t18068 t17156))))))))
(.left true 215937500000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17463 t17137)
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17463 t17205)
(.stop 191 t17463 t17206))
(.right true 193437500000000000000000000
(.stop 95 t17463 t17155)
(.stop 191 t17463 t17156))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17464 t17137)
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17464 t17205)
(.left false 937500000000000000000000000
(.left true 258652343750000000000000000
(.stop 127 t18095 t17206)
(.stop 159 t18096 t17206))
(.stop 191 t18080 t17206)))
(.right true 193437500000000000000000000
(.stop 127 t17464 t17155)
(.left false 937500000000000000000000000
(.stop 255 t18079 t17156)
(.stop 191 t18080 t17156)))))
(.right true 163750000000000000000000000
(.right false 300125000000000000000000000
(.stop 159 t17465 t18038)
(.stop 159 t17465 t18039))
(.right false 300125000000000000000000000
(.left false 937500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17466 t17205)
(.left true 372558593750000000000000000
(.stop 255 t18081 t17206)
(.stop 255 t18082 t17206)))
(.right true 193437500000000000000000000
(.stop 127 t17467 t17205)
(.left true 372558593750000000000000000
(.stop 159 t18085 t17206)
(.stop 159 t18086 t17206))))
(.left false 937500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17466 t17155)
(.left true 372558593750000000000000000
(.stop 159 t18081 t17156)
(.stop 159 t18082 t17156)))
(.right true 193437500000000000000000000
(.stop 127 t17467 t17155)
(.left true 372558593750000000000000000
(.stop 159 t18085 t17156)
(.stop 159 t18086 t17156)))))))))))
(.right false 514500000000000000000000000
(.left true 215937500000000000000000000
(.right false 428750000000000000000000000
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17458 t17159)
(.right true 193437500000000000000000000
(.stop 127 t17458 t17169)
(.right false 385875000000000000000000000
(.stop 255 t17458 t17175)
(.stop 255 t17458 t17176))))
(.right true 163750000000000000000000000
(.stop 95 t17463 t17159)
(.right true 193437500000000000000000000
(.stop 127 t17463 t17169)
(.right false 385875000000000000000000000
(.stop 191 t17463 t17175)
(.stop 191 t17463 t17176)))))
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17458 t17167)
(.right true 193437500000000000000000000
(.stop 127 t17458 t17173)
(.right false 471625000000000000000000000
(.stop 191 t17458 t17833)
(.stop 159 t17458 t17834))))
(.right true 163750000000000000000000000
(.stop 95 t17463 t17167)
(.right true 193437500000000000000000000
(.stop 127 t17463 t17173)
(.right false 471625000000000000000000000
(.stop 159 t17463 t17833)
(.stop 159 t17463 t17834))))))
(.left false 875000000000000000000000000
(.right false 428750000000000000000000000
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17459 t17159)
(.right true 193437500000000000000000000
(.stop 159 t17459 t17169)
(.right false 385875000000000000000000000
(.left false 812500000000000000000000000
(.left true 258652343750000000000000000
(.stop 159 t18069 t17175)
(.stop 159 t18070 t17175))
(.stop 255 t18062 t17175))
(.left false 812500000000000000000000000
(.stop 255 t18061 t17176)
(.stop 191 t18062 t17176)))))
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t17469 t17159)
(.stop 159 t17470 t17159))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 159 t17469 t17169)
(.left false 812500000000000000000000000
(.right false 385875000000000000000000000
(.stop 191 t18065 t17175)
(.stop 159 t18065 t17176))
(.right false 385875000000000000000000000
(.stop 159 t18067 t17175)
(.stop 159 t18067 t17176))))
(.left false 812500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18066 t17169)
(.right false 385875000000000000000000000
(.stop 191 t18066 t17175)
(.stop 159 t18066 t17176)))
(.right true 193437500000000000000000000
(.stop 127 t18068 t17169)
(.right false 385875000000000000000000000
(.stop 159 t18068 t17175)
(.stop 159 t18068 t17176)))))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17459 t17167)
(.right true 193437500000000000000000000
(.stop 127 t17459 t17173)
(.left false 812500000000000000000000000
(.left true 258652343750000000000000000
(.stop 159 t18069 t17174)
(.stop 191 t18070 t17174))
(.right false 471625000000000000000000000
(.stop 159 t18062 t17833)
(.stop 159 t18062 t17834)))))
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t17469 t17167)
(.stop 159 t17470 t17167))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 159 t17469 t17173)
(.left false 812500000000000000000000000
(.stop 191 t18065 t17174)
(.stop 191 t18067 t17174)))
(.left false 812500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18066 t17173)
(.stop 255 t18066 t17174))
(.right true 193437500000000000000000000
(.stop 127 t18068 t17173)
(.stop 191 t18068 t17174)))))))
(.right false 428750000000000000000000000
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17464 t17159)
(.right true 193437500000000000000000000
(.stop 127 t17464 t17169)
(.right false 385875000000000000000000000
(.left false 937500000000000000000000000
(.stop 191 t18079 t17175)
(.stop 159 t18080 t17175))
(.left false 937500000000000000000000000
(.stop 159 t18079 t17176)
(.stop 159 t18080 t17176)))))
(.right true 163750000000000000000000000
(.stop 191 t17465 t17159)
(.right true 193437500000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t17466 t17169)
(.stop 159 t17467 t17169))
(.left false 937500000000000000000000000
(.left true 372558593750000000000000000
(.right false 385875000000000000000000000
(.stop 159 t18081 t17175)
(.stop 159 t18081 t17176))
(.right false 385875000000000000000000000
(.stop 159 t18082 t17175)
(.stop 159 t18082 t17176)))
(.right false 385875000000000000000000000
(.stop 255 t17467 t17175)
(.stop 191 t17467 t17176))))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17464 t17167)
(.right true 193437500000000000000000000
(.stop 127 t17464 t17173)
(.right false 471625000000000000000000000
(.stop 191 t17464 t17833)
(.stop 159 t17464 t17834))))
(.right true 163750000000000000000000000
(.stop 191 t17465 t17167)
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17471 t17173)
(.left false 937500000000000000000000000
(.stop 159 t18081 t17174)
(.stop 159 t18085 t17174)))
(.left false 937500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18082 t17173)
(.stop 159 t18082 t17174))
(.stop 255 t18086 t17168))))))))
(.left true 215937500000000000000000000
(.right false 600250000000000000000000000
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17458 t17183)
(.right true 193437500000000000000000000
(.stop 127 t17458 t17225)
(.stop 191 t17458 t17226)))
(.right true 163750000000000000000000000
(.stop 95 t17463 t17183)
(.right true 193437500000000000000000000
(.stop 127 t17463 t17225)
(.stop 159 t17463 t17226))))
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17458 t17190)
(.stop 191 t17458 t17192))
(.right true 163750000000000000000000000
(.stop 95 t17463 t17190)
(.stop 191 t17463 t17192))))
(.left false 875000000000000000000000000
(.left true 310859375000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17459 t17183)
(.right true 193437500000000000000000000
(.stop 127 t17459 t17225)
(.left true 258652343750000000000000000
(.stop 159 t18097 t17226)
(.stop 191 t18098 t17226))))
(.right true 163750000000000000000000000
(.stop 127 t17459 t17190)
(.right true 193437500000000000000000000
(.stop 127 t17459 t17780)
(.stop 191 t17459 t17781))))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t17469 t17183)
(.stop 159 t17470 t17183))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17469 t17225)
(.stop 255 t17469 t17226))
(.left false 812500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18066 t17225)
(.stop 191 t18066 t17226))
(.stop 191 t18068 t17184))))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17469 t17190)
(.stop 319 t17469 t17192))
(.right true 163750000000000000000000000
(.stop 159 t17470 t17190)
(.left false 812500000000000000000000000
(.stop 255 t18066 t17192)
(.stop 159 t18068 t17192))))))
(.left true 310859375000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17464 t17183)
(.right true 193437500000000000000000000
(.stop 127 t17464 t17225)
(.stop 191 t17464 t17226)))
(.right true 163750000000000000000000000
(.stop 127 t17464 t17190)
(.stop 191 t17464 t17192)))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t17465 t17183)
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17471 t17225)
(.stop 159 t17471 t17226))
(.left false 937500000000000000000000000
(.stop 159 t18082 t17184)
(.stop 159 t18086 t17184))))
(.right true 163750000000000000000000000
(.stop 159 t17465 t17190)
(.left true 372558593750000000000000000
(.stop 159 t17471 t17192)
(.stop 255 t17472 t17192)))))))))
(.right false 343000000000000000000000000
(.left true 823437500000000000000000000
(.left false 875000000000000000000000000
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.right false 85750000000000000000000000
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17473 t17194)
(.right false 42875000000000000000000000
(.stop 95 t17473 t17982)
(.stop 127 t17473 t17984)))
(.right true 163750000000000000000000000
(.right false 42875000000000000000000000
(.stop 95 t17480 t18099)
(.stop 95 t17480 t18100))
(.right false 42875000000000000000000000
(.stop 95 t17480 t17982)
(.stop 95 t17480 t17984))))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17476 t17194)
(.right false 42875000000000000000000000
(.stop 127 t17476 t17982)
(.right true 193437500000000000000000000
(.stop 95 t17476 t18063)
(.stop 95 t17476 t18064))))
(.right true 163750000000000000000000000
(.right false 42875000000000000000000000
(.stop 127 t17477 t18099)
(.stop 127 t17477 t18100))
(.right false 42875000000000000000000000
(.stop 127 t17477 t17982)
(.right true 193437500000000000000000000
(.stop 95 t17477 t18063)
(.stop 95 t17477 t18064))))))
(.left false 812500000000000000000000000
(.right true 163750000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t17473 t17143)
(.right false 128625000000000000000000000
(.stop 127 t17480 t18036)
(.stop 127 t17480 t18037)))
(.left true 524433593750000000000000000
(.right false 128625000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17473 t17987)
(.stop 95 t17473 t17988))
(.right true 193437500000000000000000000
(.stop 95 t17473 t17977)
(.left false 781250000000000000000000000
(.stop 95 t18101 t17978)
(.stop 127 t18102 t17978))))
(.right false 128625000000000000000000000
(.stop 95 t17480 t17145)
(.stop 127 t17480 t17146))))
(.right true 163750000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t17476 t17143)
(.right false 128625000000000000000000000
(.stop 159 t17477 t18036)
(.stop 127 t17477 t18037)))
(.left true 524433593750000000000000000
(.right false 128625000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17476 t17987)
(.left false 843750000000000000000000000
(.stop 95 t18103 t17988)
(.stop 95 t18104 t17988)))
(.right true 193437500000000000000000000
(.stop 95 t17476 t17977)
(.left false 843750000000000000000000000
(.stop 127 t18103 t17978)
(.stop 127 t18104 t17978))))
(.right false 128625000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17477 t17987)
(.stop 95 t17477 t17988))
(.right true 193437500000000000000000000
(.stop 95 t17477 t17977)
(.stop 95 t17477 t17978)))))))
(.right false 85750000000000000000000000
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 191 t17487 t17194)
(.stop 159 t17488 t17194))
(.right false 42875000000000000000000000
(.stop 95 t18105 t17982)
(.stop 95 t18105 t17984)))
(.right true 163750000000000000000000000
(.left false 781250000000000000000000000
(.stop 95 t17491 t17194)
(.stop 127 t17492 t17194))
(.stop 95 t18106 t17195)))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left false 843750000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t17497 t17194)
(.stop 127 t17498 t17194))
(.left true 663256835937500000000000000
(.stop 159 t17499 t17194)
(.right false 42875000000000000000000000
(.stop 95 t17500 t18099)
(.stop 95 t17500 t18100))))
(.right false 42875000000000000000000000
(.stop 127 t18107 t17982)
(.left false 843750000000000000000000000
(.stop 95 t17501 t17984)
(.stop 95 t18108 t17984))))
(.right true 163750000000000000000000000
(.left false 843750000000000000000000000
(.left true 767670898437500000000000000
(.stop 95 t17502 t17194)
(.stop 95 t17503 t17194))
(.left true 767670898437500000000000000
(.right false 42875000000000000000000000
(.stop 95 t17504 t18099)
(.stop 95 t17504 t18100))
(.stop 95 t17505 t17194)))
(.left false 843750000000000000000000000
(.stop 95 t18109 t17195)
(.stop 95 t18110 t17195)))))
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.right false 128625000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t17487 t18036)
(.stop 95 t17488 t18036))
(.left true 663256835937500000000000000
(.stop 127 t17487 t18037)
(.stop 127 t17488 t18037)))
(.right false 128625000000000000000000000
(.stop 95 t18105 t17145)
(.stop 127 t18105 t17146)))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.right false 128625000000000000000000000
(.stop 95 t17514 t18036)
(.stop 127 t17514 t18037))
(.stop 127 t17515 t17143))
(.stop 127 t18106 t17144)))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.right false 128625000000000000000000000
(.left false 843750000000000000000000000
(.stop 159 t17501 t18036)
(.left true 663256835937500000000000000
(.stop 127 t17499 t18036)
(.stop 127 t17500 t18036)))
(.left false 843750000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t17497 t18037)
(.stop 127 t17498 t18037))
(.left true 663256835937500000000000000
(.stop 127 t17499 t18037)
(.stop 127 t17500 t18037))))
(.right false 128625000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18107 t17987)
(.stop 95 t18107 t17988))
(.right true 193437500000000000000000000
(.stop 95 t18107 t17977)
(.stop 95 t18107 t17978))))
(.right true 163750000000000000000000000
(.right false 128625000000000000000000000
(.left false 843750000000000000000000000
(.left true 767670898437500000000000000
(.stop 95 t17502 t18036)
(.stop 95 t17503 t18036))
(.left true 767670898437500000000000000
(.stop 127 t17504 t18036)
(.stop 95 t17505 t18036)))
(.left false 843750000000000000000000000
(.left true 767670898437500000000000000
(.stop 95 t17502 t18037)
(.stop 95 t17503 t18037))
(.left true 767670898437500000000000000
(.stop 127 t17504 t18037)
(.stop 95 t17505 t18037))))
(.right false 128625000000000000000000000
(.stop 127 t18111 t17145)
(.stop 127 t18111 t17146)))))))
(.right false 257250000000000000000000000
(.left true 614609375000000000000000000
(.right false 214375000000000000000000000
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17473 t17147)
(.right true 193437500000000000000000000
(.stop 95 t17473 t17825)
(.left false 781250000000000000000000000
(.stop 127 t18101 t17826)
(.stop 127 t18102 t17826))))
(.right true 163750000000000000000000000
(.stop 127 t17480 t17147)
(.stop 159 t17480 t17135)))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17476 t17147)
(.right true 193437500000000000000000000
(.stop 127 t17476 t17825)
(.left false 843750000000000000000000000
(.stop 127 t18103 t17826)
(.stop 159 t18104 t17826))))
(.right true 163750000000000000000000000
(.stop 159 t17477 t17147)
(.right true 193437500000000000000000000
(.stop 127 t17477 t17825)
(.stop 127 t17477 t17826)))))
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17473 t17149)
(.right true 193437500000000000000000000
(.stop 127 t17473 t17823)
(.left true 482905273437500000000000000
(.stop 159 t18112 t17824)
(.stop 127 t18113 t17824))))
(.right true 163750000000000000000000000
(.stop 159 t17480 t17149)
(.right true 193437500000000000000000000
(.stop 127 t17480 t17823)
(.stop 127 t17480 t17824))))
(.right true 163750000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t17476 t17149)
(.stop 159 t17477 t17149))
(.left true 524433593750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17476 t17823)
(.left false 843750000000000000000000000
(.stop 159 t18103 t17824)
(.stop 159 t18104 t17824)))
(.right true 193437500000000000000000000
(.stop 127 t17477 t17823)
(.stop 127 t17477 t17824))))))
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t17487 t17147)
(.stop 127 t17488 t17147))
(.stop 127 t18105 t17135))
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t17487 t17149)
(.stop 159 t17488 t17149))
(.stop 127 t18105 t17136)))
(.right true 163750000000000000000000000
(.right false 214375000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t17514 t17147)
(.stop 95 t17515 t17147))
(.left true 767670898437500000000000000
(.stop 159 t17514 t17149)
(.stop 127 t17515 t17149)))
(.right false 214375000000000000000000000
(.stop 95 t18106 t17135)
(.stop 95 t18106 t17136))))
(.left true 714277343750000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t17516 t17147)
(.left false 843750000000000000000000000
(.stop 127 t17498 t17147)
(.stop 127 t17500 t17147)))
(.stop 191 t18107 t17135))
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t17516 t17149)
(.left false 843750000000000000000000000
(.stop 127 t17498 t17149)
(.stop 127 t17500 t17149)))
(.stop 159 t18107 t17136)))
(.right true 163750000000000000000000000
(.right false 214375000000000000000000000
(.left false 843750000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t17502 t17147)
(.stop 95 t17503 t17147))
(.left true 767670898437500000000000000
(.stop 127 t17504 t17147)
(.stop 127 t17505 t17147)))
(.left true 767670898437500000000000000
(.left false 843750000000000000000000000
(.stop 127 t17502 t17149)
(.stop 127 t17504 t17149))
(.stop 255 t18114 t17149)))
(.right false 214375000000000000000000000
(.stop 127 t18111 t17135)
(.stop 127 t18111 t17136))))))
(.left true 614609375000000000000000000
(.right true 163750000000000000000000000
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.stop 159 t17473 t17137)
(.right false 300125000000000000000000000
(.stop 159 t17480 t18038)
(.stop 255 t17480 t18039)))
(.left true 524433593750000000000000000
(.stop 159 t17476 t17137)
(.right false 300125000000000000000000000
(.stop 191 t17477 t18038)
(.stop 191 t17477 t18039))))
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17473 t17205)
(.left true 482905273437500000000000000
(.stop 159 t18112 t17206)
(.stop 127 t18113 t17206)))
(.right true 193437500000000000000000000
(.stop 127 t17473 t17155)
(.stop 191 t17473 t17156)))
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17480 t17205)
(.stop 127 t17480 t17206))
(.stop 255 t17480 t17142)))
(.left true 524433593750000000000000000
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17476 t17205)
(.left true 482905273437500000000000000
(.stop 159 t18115 t17206)
(.stop 127 t18116 t17206)))
(.right true 193437500000000000000000000
(.stop 127 t17476 t17155)
(.stop 191 t17476 t17156)))
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17477 t17205)
(.stop 127 t17477 t17206))
(.right true 193437500000000000000000000
(.stop 127 t17477 t17155)
(.stop 127 t17477 t17156))))))
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.right false 300125000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t17487 t18038)
(.stop 191 t17488 t18038))
(.left true 663256835937500000000000000
(.stop 191 t17487 t18039)
(.stop 255 t17488 t18039)))
(.right false 300125000000000000000000000
(.stop 127 t18105 t17141)
(.stop 159 t18105 t17142)))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.right false 300125000000000000000000000
(.stop 191 t17514 t18038)
(.stop 255 t17514 t18039))
(.left false 781250000000000000000000000
(.stop 127 t17495 t17137)
(.stop 127 t17496 t17137)))
(.right false 300125000000000000000000000
(.stop 127 t18106 t17141)
(.stop 127 t18106 t17142))))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.right false 300125000000000000000000000
(.left true 663256835937500000000000000
(.stop 191 t17516 t18038)
(.stop 319 t18117 t18038))
(.left true 663256835937500000000000000
(.stop 191 t17516 t18039)
(.stop 319 t18117 t18039)))
(.right false 300125000000000000000000000
(.stop 159 t18107 t17141)
(.stop 191 t18107 t17142)))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.right false 300125000000000000000000000
(.stop 319 t18118 t18038)
(.stop 319 t18118 t18039))
(.left false 843750000000000000000000000
(.stop 159 t17503 t17137)
(.stop 319 t17505 t17137)))
(.right false 300125000000000000000000000
(.stop 127 t18111 t17141)
(.stop 159 t18111 t17142))))))))
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.right false 85750000000000000000000000
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17517 t17194)
(.right false 42875000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17517 t18083)
(.stop 95 t17517 t18084))
(.right true 193437500000000000000000000
(.stop 95 t17517 t18063)
(.stop 127 t17517 t18064))))
(.right true 163750000000000000000000000
(.right false 42875000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t17519 t18099)
(.stop 95 t17520 t18099))
(.left false 906250000000000000000000000
(.stop 95 t17519 t18100)
(.stop 127 t17520 t18100)))
(.right false 42875000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17518 t18083)
(.stop 95 t17518 t18084))
(.right true 193437500000000000000000000
(.stop 95 t17518 t18063)
(.stop 95 t17518 t18064)))))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17521 t17194)
(.right false 42875000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17521 t18083)
(.stop 95 t17521 t18084))
(.right true 193437500000000000000000000
(.stop 95 t17521 t18063)
(.stop 127 t17521 t18064))))
(.right true 163750000000000000000000000
(.right false 42875000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t17522 t18099)
(.stop 95 t17523 t18099))
(.left false 968750000000000000000000000
(.stop 127 t17522 t18100)
(.stop 95 t17523 t18100)))
(.right false 42875000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17524 t18083)
(.stop 95 t17524 t18084))
(.right true 193437500000000000000000000
(.stop 95 t17524 t18063)
(.stop 95 t17524 t18064))))))
(.left false 937500000000000000000000000
(.right true 163750000000000000000000000
(.left true 524433593750000000000000000
(.stop 159 t17517 t17143)
(.right false 128625000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t17519 t18036)
(.stop 127 t17520 t18036))
(.stop 159 t17518 t18037)))
(.left true 524433593750000000000000000
(.right false 128625000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17517 t17987)
(.left false 906250000000000000000000000
(.stop 95 t18119 t17988)
(.stop 127 t18120 t17988)))
(.right true 193437500000000000000000000
(.stop 95 t17517 t17977)
(.left false 906250000000000000000000000
(.stop 127 t18119 t17978)
(.stop 127 t18120 t17978))))
(.right false 128625000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17518 t17987)
(.stop 95 t17518 t17988))
(.right true 193437500000000000000000000
(.stop 127 t17518 t17977)
(.stop 127 t17518 t17978)))))
(.right true 163750000000000000000000000
(.left true 524433593750000000000000000
(.stop 159 t17521 t17143)
(.right false 128625000000000000000000000
(.stop 159 t17524 t18036)
(.stop 127 t17524 t18037)))
(.right false 128625000000000000000000000
(.left true 524433593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17521 t17987)
(.left false 968750000000000000000000000
(.stop 127 t18121 t17988)
(.stop 127 t18122 t17988)))
(.right true 193437500000000000000000000
(.stop 127 t17524 t17987)
(.stop 127 t17524 t17988)))
(.left true 524433593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17521 t17977)
(.left false 968750000000000000000000000
(.stop 127 t18121 t17978)
(.stop 127 t18122 t17978)))
(.right true 193437500000000000000000000
(.stop 127 t17524 t17977)
(.stop 127 t17524 t17978)))))))
(.right false 85750000000000000000000000
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left false 906250000000000000000000000
(.right false 42875000000000000000000000
(.left true 663256835937500000000000000
(.stop 95 t17525 t18099)
(.stop 127 t17526 t18099))
(.left true 663256835937500000000000000
(.stop 127 t17525 t18100)
(.stop 127 t17526 t18100)))
(.right false 42875000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t17527 t18099)
(.left true 688470458984375000000000000
(.stop 127 t17528 t18099)
(.stop 127 t17529 t18099)))
(.left true 663256835937500000000000000
(.stop 127 t17527 t18100)
(.left true 688470458984375000000000000
(.stop 127 t17528 t18100)
(.stop 127 t17529 t18100)))))
(.right false 42875000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t18123 t17982)
(.stop 95 t18124 t17982))
(.left false 906250000000000000000000000
(.stop 95 t18123 t17984)
(.stop 95 t18124 t17984))))
(.right true 163750000000000000000000000
(.left false 906250000000000000000000000
(.left true 767670898437500000000000000
(.right false 42875000000000000000000000
(.stop 127 t17532 t18099)
(.stop 127 t17532 t18100))
(.right false 42875000000000000000000000
(.stop 95 t17533 t18099)
(.stop 95 t17533 t18100)))
(.left true 767670898437500000000000000
(.right false 42875000000000000000000000
(.left true 740677490234375000000000000
(.stop 127 t17534 t18099)
(.stop 127 t17535 t18099))
(.left true 740677490234375000000000000
(.stop 127 t17534 t18100)
(.stop 127 t17535 t18100)))
(.right false 42875000000000000000000000
(.stop 127 t17538 t18099)
(.stop 127 t17538 t18100))))
(.left false 906250000000000000000000000
(.stop 127 t18125 t17195)
(.right false 42875000000000000000000000
(.stop 95 t18126 t17982)
(.stop 95 t18126 t17984)))))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left false 968750000000000000000000000
(.right false 42875000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t17549 t18099)
(.left false 953125000000000000000000000
(.left true 688470458984375000000000000
(.stop 127 t17553 t18099)
(.stop 127 t17554 t18099))
(.left true 688470458984375000000000000
(.stop 127 t17551 t18099)
(.stop 127 t17552 t18099))))
(.left true 663256835937500000000000000
(.stop 127 t17549 t18100)
(.left false 953125000000000000000000000
(.stop 191 t17550 t18100)
(.left true 688470458984375000000000000
(.stop 127 t17551 t18100)
(.stop 127 t17552 t18100)))))
(.right false 42875000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t17557 t18099)
(.left false 984375000000000000000000000
(.left true 688470458984375000000000000
(.stop 127 t17558 t18099)
(.stop 127 t17559 t18099))
(.left true 688470458984375000000000000
(.stop 127 t17560 t18099)
(.stop 127 t17561 t18099))))
(.left true 663256835937500000000000000
(.stop 127 t17557 t18100)
(.left false 984375000000000000000000000
(.right false 64312500000000000000000000
(.stop 127 t17583 t18127)
(.stop 127 t17583 t18128))
(.right false 64312500000000000000000000
(.stop 127 t17562 t18127)
(.stop 127 t17562 t18128))))))
(.right false 42875000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t18129 t17982)
(.right true 193437500000000000000000000
(.stop 95 t18130 t18083)
(.stop 95 t18130 t18084)))
(.left false 968750000000000000000000000
(.stop 127 t18129 t17984)
(.right true 193437500000000000000000000
(.stop 95 t18130 t18063)
(.stop 95 t18130 t18064)))))
(.right true 163750000000000000000000000
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.right false 42875000000000000000000000
(.left false 953125000000000000000000000
(.left true 740677490234375000000000000
(.stop 127 t17566 t18099)
(.stop 127 t17567 t18099))
(.left true 740677490234375000000000000
(.stop 127 t17564 t18099)
(.stop 127 t17565 t18099)))
(.left false 953125000000000000000000000
(.stop 159 t17563 t18100)
(.left true 740677490234375000000000000
(.stop 127 t17564 t18100)
(.stop 127 t17565 t18100))))
(.right false 42875000000000000000000000
(.left false 953125000000000000000000000
(.stop 127 t17568 t18099)
(.left true 795257568359375000000000000
(.stop 127 t17570 t18099)
(.stop 95 t17571 t18099)))
(.left false 953125000000000000000000000
(.stop 127 t17568 t18100)
(.stop 127 t17569 t18100))))
(.left true 767670898437500000000000000
(.right false 42875000000000000000000000
(.left false 984375000000000000000000000
(.left true 740677490234375000000000000
(.right false 21437500000000000000000000
(.stop 127 t17572 t18131)
(.stop 127 t17572 t18132))
(.right false 21437500000000000000000000
(.stop 127 t17573 t18131)
(.stop 127 t17573 t18132)))
(.left true 740677490234375000000000000
(.right false 21437500000000000000000000
(.stop 127 t17574 t18131)
(.stop 127 t17574 t18132))
(.right false 21437500000000000000000000
(.stop 127 t17575 t18131)
(.stop 127 t17575 t18132))))
(.left false 984375000000000000000000000
(.left true 740677490234375000000000000
(.stop 127 t17572 t18100)
(.stop 127 t17573 t18100))
(.left true 740677490234375000000000000
(.stop 127 t17574 t18100)
(.stop 127 t17575 t18100))))
(.right false 42875000000000000000000000
(.left false 984375000000000000000000000
(.left true 795257568359375000000000000
(.stop 127 t17578 t18099)
(.stop 95 t17579 t18099))
(.left true 795257568359375000000000000
(.stop 159 t17580 t18099)
(.stop 127 t17581 t18099)))
(.left false 984375000000000000000000000
(.left true 795257568359375000000000000
(.stop 127 t17578 t18100)
(.stop 95 t17579 t18100))
(.left true 795257568359375000000000000
(.stop 127 t17580 t18100)
(.stop 127 t17581 t18100))))))
(.left false 968750000000000000000000000
(.right false 42875000000000000000000000
(.stop 95 t18133 t17982)
(.stop 127 t18133 t17984))
(.right false 42875000000000000000000000
(.left true 767670898437500000000000000
(.stop 95 t17595 t17982)
(.stop 95 t17596 t17982))
(.left true 767670898437500000000000000
(.stop 95 t17595 t17984)
(.stop 95 t17596 t17984)))))))
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.right false 128625000000000000000000000
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t17525 t18036)
(.stop 127 t17526 t18036))
(.left true 663256835937500000000000000
(.stop 127 t17527 t18036)
(.stop 191 t17541 t18036)))
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t17525 t18037)
(.stop 127 t17526 t18037))
(.left true 663256835937500000000000000
(.stop 127 t17527 t18037)
(.stop 127 t17541 t18037))))
(.right false 128625000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18134 t17987)
(.stop 95 t18134 t17988))
(.right true 193437500000000000000000000
(.stop 127 t18134 t17977)
(.stop 95 t18134 t17978))))
(.right true 163750000000000000000000000
(.right false 128625000000000000000000000
(.left false 906250000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t17532 t18036)
(.stop 127 t17533 t18036))
(.left true 767670898437500000000000000
(.stop 159 t17546 t18036)
(.stop 127 t17538 t18036)))
(.left false 906250000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t17532 t18037)
(.stop 127 t17533 t18037))
(.left true 767670898437500000000000000
(.stop 127 t17546 t18037)
(.stop 127 t17538 t18037))))
(.right false 128625000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t18125 t17145)
(.stop 95 t18126 t17145))
(.left false 906250000000000000000000000
(.stop 95 t18125 t17146)
(.stop 95 t18126 t17146)))))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.right false 128625000000000000000000000
(.left false 968750000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t17549 t18036)
(.right false 107187500000000000000000000
(.stop 127 t17582 t18135)
(.stop 127 t17582 t18136)))
(.left true 663256835937500000000000000
(.stop 127 t17557 t18036)
(.right false 107187500000000000000000000
(.stop 127 t17584 t18135)
(.stop 127 t17584 t18136))))
(.left false 968750000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t17549 t18037)
(.stop 159 t17582 t18037))
(.left true 663256835937500000000000000
(.stop 127 t17557 t18037)
(.stop 127 t17584 t18037))))
(.right false 128625000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t18129 t17145)
(.stop 127 t18130 t17145))
(.right true 193437500000000000000000000
(.stop 127 t18137 t17977)
(.stop 95 t18137 t17978))))
(.right true 163750000000000000000000000
(.right false 128625000000000000000000000
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.right false 107187500000000000000000000
(.stop 127 t17588 t18135)
(.stop 127 t17588 t18136))
(.stop 191 t17589 t18036))
(.left true 767670898437500000000000000
(.right false 107187500000000000000000000
(.stop 127 t17595 t18135)
(.stop 127 t17595 t18136))
(.left false 984375000000000000000000000
(.stop 127 t17593 t18036)
(.stop 127 t17594 t18036))))
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t17588 t18037)
(.stop 127 t17589 t18037))
(.left true 767670898437500000000000000
(.stop 127 t17595 t18037)
(.stop 127 t17596 t18037))))
(.right false 128625000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t18133 t17145)
(.stop 127 t18138 t17145))
(.left false 968750000000000000000000000
(.stop 127 t18133 t17146)
(.stop 127 t18138 t17146))))))))
(.right false 257250000000000000000000000
(.left true 614609375000000000000000000
(.right false 214375000000000000000000000
(.left false 937500000000000000000000000
(.right true 163750000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t17517 t17147)
(.stop 159 t17518 t17147))
(.left true 524433593750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17517 t17825)
(.left false 906250000000000000000000000
(.stop 159 t18119 t17826)
(.stop 159 t18120 t17826)))
(.right true 193437500000000000000000000
(.stop 127 t17518 t17825)
(.stop 127 t17518 t17826))))
(.right true 163750000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t17521 t17147)
(.stop 127 t17524 t17147))
(.left true 524433593750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17521 t17825)
(.left false 968750000000000000000000000
(.stop 159 t18121 t17826)
(.stop 127 t18122 t17826)))
(.right true 193437500000000000000000000
(.stop 127 t17524 t17825)
(.stop 127 t17524 t17826)))))
(.left false 937500000000000000000000000
(.right true 163750000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t17517 t17149)
(.stop 159 t17518 t17149))
(.left true 524433593750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17517 t17823)
(.left false 906250000000000000000000000
(.stop 159 t18119 t17824)
(.stop 159 t18120 t17824)))
(.right true 193437500000000000000000000
(.stop 127 t17518 t17823)
(.stop 127 t17518 t17824))))
(.right true 163750000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t17521 t17149)
(.stop 127 t17524 t17149))
(.left true 524433593750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17521 t17823)
(.left false 968750000000000000000000000
(.stop 159 t18121 t17824)
(.stop 127 t18122 t17824)))
(.right true 193437500000000000000000000
(.stop 127 t17524 t17823)
(.stop 127 t17524 t17824))))))
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t17525 t17147)
(.stop 127 t17526 t17147))
(.left true 663256835937500000000000000
(.stop 127 t17527 t17147)
(.stop 127 t17541 t17147)))
(.right true 193437500000000000000000000
(.stop 127 t18134 t17825)
(.stop 95 t18134 t17826)))
(.right true 163750000000000000000000000
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t17525 t17149)
(.stop 127 t17526 t17149))
(.left true 663256835937500000000000000
(.stop 127 t17527 t17149)
(.stop 159 t17541 t17149)))
(.right true 193437500000000000000000000
(.stop 127 t18134 t17823)
(.stop 95 t18134 t17824))))
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.left false 906250000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t17532 t17147)
(.stop 127 t17533 t17147))
(.left true 767670898437500000000000000
(.stop 127 t17546 t17147)
(.stop 127 t17538 t17147)))
(.left false 906250000000000000000000000
(.stop 95 t18125 t17135)
(.stop 127 t18126 t17135)))
(.right true 163750000000000000000000000
(.left false 906250000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t17532 t17149)
(.stop 127 t17533 t17149))
(.left true 767670898437500000000000000
(.stop 127 t17546 t17149)
(.stop 127 t17538 t17149)))
(.left false 906250000000000000000000000
(.stop 95 t18125 t17136)
(.stop 127 t18126 t17136)))))
(.left true 714277343750000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.left false 968750000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t17549 t17147)
(.stop 127 t17582 t17147))
(.left true 663256835937500000000000000
(.stop 127 t17557 t17147)
(.stop 127 t17584 t17147)))
(.right true 193437500000000000000000000
(.stop 127 t18137 t17825)
(.stop 95 t18137 t17826)))
(.right true 163750000000000000000000000
(.left false 968750000000000000000000000
(.stop 319 t18129 t17149)
(.stop 191 t18130 t17149))
(.right true 193437500000000000000000000
(.stop 127 t18137 t17823)
(.stop 95 t18137 t17824))))
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t17588 t17147)
(.stop 127 t17589 t17147))
(.left true 767670898437500000000000000
(.stop 127 t17595 t17147)
(.stop 127 t17596 t17147)))
(.left false 968750000000000000000000000
(.stop 127 t18133 t17135)
(.stop 127 t18138 t17135)))
(.right true 163750000000000000000000000
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t17588 t17149)
(.stop 127 t17589 t17149))
(.stop 191 t18138 t17149))
(.left false 968750000000000000000000000
(.stop 127 t18133 t17136)
(.stop 127 t18138 t17136)))))))
(.left true 614609375000000000000000000
(.right true 163750000000000000000000000
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.stop 159 t17517 t17137)
(.right false 300125000000000000000000000
(.stop 159 t17518 t18038)
(.stop 159 t17518 t18039)))
(.left true 524433593750000000000000000
(.stop 127 t17521 t17137)
(.right false 300125000000000000000000000
(.stop 127 t17524 t18038)
(.stop 127 t17524 t18039))))
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17517 t17205)
(.stop 255 t17517 t17206))
(.right true 193437500000000000000000000
(.stop 127 t17517 t17155)
(.stop 159 t17517 t17156)))
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17518 t17205)
(.stop 127 t17518 t17206))
(.right true 193437500000000000000000000
(.stop 127 t17518 t17155)
(.stop 127 t17518 t17156))))
(.left true 524433593750000000000000000
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17521 t17205)
(.stop 159 t17521 t17206))
(.right true 193437500000000000000000000
(.stop 127 t17521 t17155)
(.stop 159 t17521 t17156)))
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17524 t17205)
(.stop 127 t17524 t17206))
(.stop 191 t17524 t17142)))))
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.right false 300125000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t17607 t18038)
(.left false 906250000000000000000000000
(.stop 159 t17526 t18038)
(.stop 159 t17541 t18038)))
(.left true 663256835937500000000000000
(.stop 191 t17607 t18039)
(.left false 906250000000000000000000000
(.stop 159 t17526 t18039)
(.stop 159 t17541 t18039))))
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18134 t17205)
(.stop 95 t18134 t17206))
(.right true 193437500000000000000000000
(.stop 127 t18134 t17155)
(.stop 95 t18134 t17156))))
(.right true 163750000000000000000000000
(.right false 300125000000000000000000000
(.left false 906250000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t17532 t18038)
(.stop 127 t17533 t18038))
(.left true 767670898437500000000000000
(.stop 159 t17546 t18038)
(.stop 127 t17538 t18038)))
(.left true 767670898437500000000000000
(.left false 906250000000000000000000000
(.stop 159 t17532 t18039)
(.stop 159 t17546 t18039))
(.left false 906250000000000000000000000
(.stop 127 t17533 t18039)
(.stop 159 t17538 t18039))))
(.right false 300125000000000000000000000
(.stop 255 t18139 t17141)
(.stop 255 t18139 t17142))))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.right false 300125000000000000000000000
(.left false 968750000000000000000000000
(.stop 255 t18129 t18038)
(.stop 191 t18130 t18038))
(.left true 663256835937500000000000000
(.stop 159 t17612 t18039)
(.stop 255 t17644 t18039)))
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18137 t17205)
(.stop 95 t18137 t17206))
(.stop 319 t18137 t17142)))
(.right true 163750000000000000000000000
(.right false 300125000000000000000000000
(.left false 968750000000000000000000000
(.stop 191 t18133 t18038)
(.stop 191 t18138 t18038))
(.left false 968750000000000000000000000
(.stop 191 t18133 t18039)
(.stop 191 t18138 t18039)))
(.right false 300125000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t18133 t17141)
(.stop 127 t18138 t17141))
(.stop 191 t18140 t17142)))))))))
(.left false 875000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 812500000000000000000000000
(.left true 942089843750000000000000000
(.right false 85750000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17650 t17194)
(.stop 63 t17650 t17195))
(.right true 163750000000000000000000000
(.stop 95 t17650 t17143)
(.stop 63 t17650 t17144)))
(.stop 63 t17651 t17727))
(.left true 942089843750000000000000000
(.right false 85750000000000000000000000
(.right true 163750000000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t17652 t17194)
(.stop 95 t17653 t17194))
(.stop 63 t18141 t17195))
(.right true 163750000000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t17652 t17143)
(.stop 127 t17653 t17143))
(.stop 95 t18141 t17144)))
(.right false 85750000000000000000000000
(.stop 63 t17656 t17131)
(.stop 95 t17656 t17132))))
(.right false 257250000000000000000000000
(.left false 812500000000000000000000000
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.stop 95 t17657 t17134)
(.stop 95 t17658 t17134))
(.stop 63 t17650 t17735))
(.stop 63 t17651 t17133))
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t17652 t17134)
(.right false 214375000000000000000000000
(.stop 95 t17653 t17147)
(.stop 127 t17653 t17149)))
(.stop 95 t18141 t17735))
(.stop 95 t17656 t17133)))
(.left false 812500000000000000000000000
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.stop 127 t17657 t17137)
(.stop 95 t17658 t17137))
(.stop 95 t17650 t17138))
(.stop 95 t17651 t17731))
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.stop 255 t17667 t17137)
(.stop 95 t17662 t17137))
(.stop 95 t18141 t17138))
(.stop 95 t17656 t17731)))))
(.right false 171500000000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t17663 t17727)
(.stop 63 t17664 t17727))
(.left false 812500000000000000000000000
(.stop 63 t17663 t17800)
(.left true 1207871093750000000000000000
(.stop 63 t17668 t17800)
(.stop 47 t17669 t17800)))))
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 937500000000000000000000000
(.left true 942089843750000000000000000
(.right false 85750000000000000000000000
(.right true 163750000000000000000000000
(.left false 906250000000000000000000000
(.stop 159 t17670 t17194)
(.left true 881577148437500000000000000
(.stop 95 t17671 t17194)
(.stop 95 t17672 t17194)))
(.stop 95 t18142 t17195))
(.right true 163750000000000000000000000
(.left false 906250000000000000000000000
(.left true 881577148437500000000000000
(.stop 95 t17673 t17143)
(.stop 95 t17674 t17143))
(.left true 881577148437500000000000000
(.stop 191 t17671 t17143)
(.stop 95 t17672 t17143)))
(.stop 95 t18142 t17144)))
(.right false 85750000000000000000000000
(.stop 95 t17675 t17131)
(.left false 906250000000000000000000000
(.stop 95 t18143 t17132)
(.stop 95 t18144 t17132))))
(.right false 85750000000000000000000000
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.left false 968750000000000000000000000
(.left true 881577148437500000000000000
(.right false 42875000000000000000000000
(.stop 95 t17676 t18099)
(.stop 95 t17676 t18100))
(.stop 95 t17677 t17194))
(.left true 881577148437500000000000000
(.right false 42875000000000000000000000
(.stop 127 t17678 t18099)
(.stop 127 t17678 t18100))
(.stop 95 t17679 t17194)))
(.left false 968750000000000000000000000
(.stop 95 t17694 t17195)
(.stop 95 t17695 t17195)))
(.left false 968750000000000000000000000
(.stop 95 t17681 t17131)
(.stop 127 t17682 t17131)))
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.left false 968750000000000000000000000
(.left true 881577148437500000000000000
(.right false 128625000000000000000000000
(.stop 95 t17676 t18036)
(.stop 95 t17676 t18037))
(.stop 95 t17677 t17143))
(.right false 128625000000000000000000000
(.left true 881577148437500000000000000
(.stop 127 t17678 t18036)
(.stop 95 t17679 t18036))
(.left true 881577148437500000000000000
(.stop 127 t17678 t18037)
(.stop 95 t17679 t18037))))
(.left false 968750000000000000000000000
(.stop 95 t17694 t17144)
(.stop 95 t17695 t17144)))
(.left false 968750000000000000000000000
(.stop 127 t17681 t17132)
(.right true 163750000000000000000000000
(.stop 95 t17682 t17143)
(.stop 63 t17682 t17144))))))
(.right false 257250000000000000000000000
(.left false 937500000000000000000000000
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.right false 214375000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t17670 t17147)
(.stop 127 t17698 t17147))
(.left false 906250000000000000000000000
(.stop 127 t17670 t17149)
(.stop 159 t17698 t17149)))
(.stop 159 t18142 t17735))
(.right true 163750000000000000000000000
(.stop 95 t17675 t17134)
(.stop 63 t17675 t17735)))
(.left true 942089843750000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.left false 968750000000000000000000000
(.stop 159 t17694 t17147)
(.stop 191 t17695 t17147))
(.stop 95 t18145 t17135))
(.right true 163750000000000000000000000
(.left false 968750000000000000000000000
(.stop 159 t17694 t17149)
(.stop 159 t17695 t17149))
(.stop 95 t18145 t17136)))
(.right true 163750000000000000000000000
(.stop 159 t17680 t17134)
(.stop 63 t17680 t17735))))
(.left false 937500000000000000000000000
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.left false 906250000000000000000000000
(.left true 881577148437500000000000000
(.stop 127 t17673 t17137)
(.stop 95 t17674 t17137))
(.left true 881577148437500000000000000
(.stop 159 t17671 t17137)
(.stop 95 t17672 t17137)))
(.stop 127 t18142 t17138))
(.right true 163750000000000000000000000
(.stop 95 t17675 t17137)
(.stop 63 t17675 t17138)))
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.left false 968750000000000000000000000
(.left true 881577148437500000000000000
(.stop 159 t17676 t17137)
(.stop 127 t17677 t17137))
(.left true 881577148437500000000000000
(.stop 191 t17678 t17137)
(.stop 127 t17679 t17137)))
(.right false 300125000000000000000000000
(.stop 95 t18145 t17141)
(.stop 95 t18145 t17142)))
(.right true 163750000000000000000000000
(.stop 127 t17680 t17137)
(.stop 95 t17680 t17138))))))
(.right false 171500000000000000000000000
(.left false 937500000000000000000000000
(.left true 1207871093750000000000000000
(.stop 63 t17686 t17727)
(.stop 47 t17687 t17727))
(.left true 1207871093750000000000000000
(.stop 95 t17688 t17727)
(.stop 47 t17689 t17727)))
(.left false 937500000000000000000000000
(.left true 1207871093750000000000000000
(.stop 127 t17686 t17800)
(.stop 47 t17687 t17800))
(.right false 257250000000000000000000000
(.left true 1207871093750000000000000000
(.stop 63 t17688 t17133)
(.stop 47 t17689 t17133))
(.left true 1207871093750000000000000000
(.stop 63 t17688 t17731)
(.stop 47 t17689 t17731))))))))
(.left true 823437500000000000000000000
(.right false 514500000000000000000000000
(.left false 875000000000000000000000000
(.left true 614609375000000000000000000
(.right false 428750000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t17473 t17159)
(.stop 159 t17476 t17159))
(.left false 812500000000000000000000000
(.right true 193437500000000000000000000
(.stop 159 t17473 t17169)
(.right false 385875000000000000000000000
(.stop 159 t17473 t17175)
(.stop 159 t17473 t17176)))
(.right true 193437500000000000000000000
(.stop 159 t17476 t17169)
(.right false 385875000000000000000000000
(.stop 159 t17476 t17175)
(.stop 159 t17476 t17176)))))
(.left false 812500000000000000000000000
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t17474 t17159)
(.stop 255 t17475 t17159))
(.right true 193437500000000000000000000
(.right false 385875000000000000000000000
(.stop 159 t17480 t17856)
(.stop 159 t17480 t17845))
(.stop 191 t17480 t17170)))
(.right true 163750000000000000000000000
(.right false 385875000000000000000000000
(.stop 255 t17477 t18146)
(.stop 255 t17477 t18147))
(.right true 193437500000000000000000000
(.right false 385875000000000000000000000
(.stop 159 t17477 t17856)
(.stop 159 t17477 t17845))
(.stop 191 t17477 t17170)))))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t17473 t17167)
(.stop 159 t17476 t17167))
(.left false 812500000000000000000000000
(.right true 193437500000000000000000000
(.stop 159 t17473 t17173)
(.stop 191 t17473 t17174))
(.right true 193437500000000000000000000
(.stop 159 t17476 t17173)
(.stop 159 t17476 t17174))))
(.left false 812500000000000000000000000
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t17474 t17167)
(.stop 255 t17475 t17167))
(.right true 193437500000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t17474 t17173)
(.stop 159 t17475 t17173))
(.stop 159 t17480 t17174)))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t17508 t17167)
(.stop 255 t17509 t17167))
(.right true 193437500000000000000000000
(.stop 255 t17477 t17173)
(.stop 159 t17477 t17174))))))
(.right false 428750000000000000000000000
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.right false 385875000000000000000000000
(.stop 191 t17487 t18146)
(.stop 255 t17487 t18147))
(.left false 781250000000000000000000000
(.stop 255 t17489 t17159)
(.stop 255 t17490 t17159)))
(.right true 193437500000000000000000000
(.stop 255 t18105 t17169)
(.stop 127 t18105 t17170)))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.left false 781250000000000000000000000
(.stop 191 t17493 t17159)
(.stop 255 t17494 t17159))
(.left false 781250000000000000000000000
(.stop 127 t17495 t17159)
(.stop 159 t17496 t17159)))
(.left true 767670898437500000000000000
(.stop 159 t17514 t17160)
(.stop 95 t17515 t17160))))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.right false 385875000000000000000000000
(.stop 255 t17516 t18146)
(.stop 255 t17516 t18147))
(.left false 843750000000000000000000000
(.stop 319 t17498 t17159)
(.right false 385875000000000000000000000
(.stop 159 t17500 t18146)
(.stop 191 t17500 t18147))))
(.right true 193437500000000000000000000
(.stop 255 t18107 t17169)
(.stop 127 t18107 t17170)))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.left false 843750000000000000000000000
(.stop 255 t17502 t17159)
(.stop 319 t17504 t17159))
(.left false 843750000000000000000000000
(.stop 191 t17503 t17159)
(.stop 191 t17505 t17159)))
(.right true 193437500000000000000000000
(.stop 191 t18111 t17169)
(.stop 95 t18111 t17170)))))
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.left false 781250000000000000000000000
(.stop 255 t17512 t17167)
(.stop 255 t17513 t17167))
(.left false 781250000000000000000000000
(.stop 255 t17489 t17167)
(.stop 255 t17490 t17167)))
(.right true 193437500000000000000000000
(.stop 255 t18105 t17173)
(.stop 127 t18105 t17174)))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.left false 781250000000000000000000000
(.stop 191 t17493 t17167)
(.stop 255 t17494 t17167))
(.left false 781250000000000000000000000
(.stop 159 t17495 t17167)
(.stop 159 t17496 t17167)))
(.left true 767670898437500000000000000
(.stop 159 t17514 t17168)
(.stop 127 t17515 t17168))))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.left false 843750000000000000000000000
(.stop 255 t17497 t17167)
(.stop 255 t17499 t17167))
(.left false 843750000000000000000000000
(.stop 319 t17498 t17167)
(.stop 319 t17500 t17167)))
(.right true 193437500000000000000000000
(.stop 255 t18107 t17173)
(.stop 127 t18107 t17174)))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.left false 843750000000000000000000000
(.stop 255 t17502 t17167)
(.stop 255 t17504 t17167))
(.left false 843750000000000000000000000
(.stop 191 t17503 t17167)
(.stop 191 t17505 t17167)))
(.left true 767670898437500000000000000
(.stop 255 t18118 t17168)
(.stop 127 t18114 t17168)))))))
(.left true 614609375000000000000000000
(.right false 428750000000000000000000000
(.right true 163750000000000000000000000
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t17517 t17159)
(.right false 385875000000000000000000000
(.stop 159 t17518 t18146)
(.stop 191 t17518 t18147)))
(.left true 524433593750000000000000000
(.stop 127 t17521 t17159)
(.stop 191 t17524 t17159)))
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.right true 193437500000000000000000000
(.stop 159 t17517 t17169)
(.right false 385875000000000000000000000
(.stop 159 t17517 t17175)
(.stop 127 t17517 t17176)))
(.right true 193437500000000000000000000
(.stop 191 t17518 t17169)
(.stop 191 t17518 t17170)))
(.left true 524433593750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17521 t17169)
(.stop 255 t17521 t17170))
(.right true 193437500000000000000000000
(.stop 159 t17524 t17169)
(.stop 159 t17524 t17170)))))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 319 t18148 t17167)
(.left false 937500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17517 t17173)
(.stop 159 t17517 t17174))
(.stop 191 t17521 t17168)))
(.left false 937500000000000000000000000
(.right true 163750000000000000000000000
(.stop 319 t17518 t17167)
(.right true 193437500000000000000000000
(.stop 191 t17518 t17173)
(.stop 127 t17518 t17174)))
(.right true 163750000000000000000000000
(.stop 191 t17524 t17167)
(.right true 193437500000000000000000000
(.stop 159 t17524 t17173)
(.stop 127 t17524 t17174))))))
(.right false 428750000000000000000000000
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.right false 385875000000000000000000000
(.stop 191 t17607 t18146)
(.stop 191 t17607 t18147))
(.right false 385875000000000000000000000
(.stop 359 t18149 t18146)
(.stop 319 t18149 t18147)))
(.right true 193437500000000000000000000
(.right false 385875000000000000000000000
(.stop 159 t18134 t17856)
(.stop 159 t18134 t17845))
(.stop 127 t18134 t17170)))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.left false 906250000000000000000000000
(.stop 255 t17532 t17159)
(.stop 319 t17546 t17159))
(.left false 906250000000000000000000000
(.stop 255 t17533 t17159)
(.stop 255 t17538 t17159)))
(.right true 193437500000000000000000000
(.stop 255 t18139 t17169)
(.stop 95 t18139 t17170))))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 255 t17612 t17159)
(.right false 385875000000000000000000000
(.stop 255 t17644 t18146)
(.stop 255 t17644 t18147)))
(.right true 193437500000000000000000000
(.stop 255 t18137 t17169)
(.stop 127 t18137 t17170)))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.left false 968750000000000000000000000
(.stop 255 t17588 t17159)
(.stop 255 t17595 t17159))
(.left false 968750000000000000000000000
(.stop 255 t17589 t17159)
(.stop 191 t17596 t17159)))
(.right true 193437500000000000000000000
(.stop 191 t18140 t17169)
(.stop 95 t18140 t17170)))))
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 319 t17607 t17167)
(.left false 906250000000000000000000000
(.stop 255 t17526 t17167)
(.stop 255 t17541 t17167)))
(.right true 193437500000000000000000000
(.stop 255 t18134 t17173)
(.stop 127 t18134 t17174)))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.left false 906250000000000000000000000
(.stop 255 t17532 t17167)
(.stop 255 t17546 t17167))
(.left false 906250000000000000000000000
(.stop 255 t17533 t17167)
(.stop 255 t17538 t17167)))
(.right true 193437500000000000000000000
(.stop 255 t18139 t17173)
(.stop 95 t18139 t17174))))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 255 t17612 t17167)
(.left false 968750000000000000000000000
(.stop 255 t17582 t17167)
(.stop 191 t17584 t17167)))
(.right true 193437500000000000000000000
(.stop 255 t18137 t17173)
(.stop 127 t18137 t17174)))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.left false 968750000000000000000000000
(.stop 255 t17588 t17167)
(.stop 191 t17595 t17167))
(.left false 968750000000000000000000000
(.stop 191 t17589 t17167)
(.stop 191 t17596 t17167)))
(.right true 193437500000000000000000000
(.stop 191 t18140 t17173)
(.stop 95 t18140 t17174))))))))
(.left false 875000000000000000000000000
(.left true 614609375000000000000000000
(.right false 600250000000000000000000000
(.left true 524433593750000000000000000
(.left false 812500000000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t17473 t17183)
(.right true 193437500000000000000000000
(.stop 159 t17473 t17225)
(.stop 191 t17473 t17226)))
(.right true 163750000000000000000000000
(.stop 159 t17476 t17183)
(.stop 255 t17476 t17184)))
(.left false 812500000000000000000000000
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 191 t17474 t17183)
(.stop 255 t17475 t17183))
(.right true 193437500000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t17474 t17225)
(.stop 191 t17475 t17225))
(.stop 191 t17480 t17226)))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t17508 t17183)
(.stop 255 t17509 t17183))
(.right true 193437500000000000000000000
(.stop 255 t17477 t17225)
(.stop 159 t17477 t17226)))))
(.left true 524433593750000000000000000
(.left false 812500000000000000000000000
(.right true 163750000000000000000000000
(.stop 191 t17473 t17190)
(.right true 193437500000000000000000000
(.stop 159 t17473 t17780)
(.stop 191 t17473 t17781)))
(.right true 163750000000000000000000000
(.stop 159 t17476 t17190)
(.stop 191 t17476 t17192)))
(.left false 812500000000000000000000000
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 191 t17474 t17190)
(.stop 319 t17475 t17190))
(.right true 193437500000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t17474 t17780)
(.stop 191 t17475 t17780))
(.stop 191 t17480 t17781)))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t17508 t17190)
(.stop 255 t17509 t17190))
(.right true 193437500000000000000000000
(.stop 255 t17477 t17780)
(.stop 159 t17477 t17781))))))
(.left true 714277343750000000000000000
(.left false 812500000000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.left false 781250000000000000000000000
(.stop 255 t17512 t17183)
(.stop 255 t17513 t17183))
(.left false 781250000000000000000000000
(.stop 319 t17489 t17183)
(.stop 319 t17490 t17183)))
(.left true 663256835937500000000000000
(.right true 193437500000000000000000000
(.stop 191 t17487 t17225)
(.stop 127 t17487 t17226))
(.right true 193437500000000000000000000
(.stop 191 t17488 t17225)
(.stop 127 t17488 t17226))))
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.left false 781250000000000000000000000
(.stop 319 t17512 t17190)
(.stop 255 t17513 t17190))
(.left false 781250000000000000000000000
(.stop 359 t17489 t17190)
(.stop 319 t17490 t17190)))
(.left true 663256835937500000000000000
(.right true 193437500000000000000000000
(.stop 191 t17487 t17780)
(.stop 127 t17487 t17781))
(.right true 193437500000000000000000000
(.stop 191 t17488 t17780)
(.stop 127 t17488 t17781)))))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.left false 843750000000000000000000000
(.stop 255 t17497 t17183)
(.stop 255 t17499 t17183))
(.left false 843750000000000000000000000
(.stop 319 t17498 t17183)
(.stop 255 t17500 t17183)))
(.right true 193437500000000000000000000
(.stop 359 t18107 t17225)
(.stop 127 t18107 t17226)))
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.left false 843750000000000000000000000
(.stop 255 t17497 t17190)
(.stop 255 t17499 t17190))
(.left false 843750000000000000000000000
(.stop 319 t17498 t17190)
(.stop 255 t17500 t17190)))
(.left true 663256835937500000000000000
(.right true 193437500000000000000000000
(.stop 191 t17516 t17780)
(.stop 127 t17516 t17781))
(.stop 255 t18117 t17192)))))
(.left false 812500000000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.left false 781250000000000000000000000
(.stop 255 t17493 t17183)
(.stop 255 t17494 t17183))
(.left false 781250000000000000000000000
(.stop 159 t17495 t17183)
(.stop 191 t17496 t17183)))
(.left true 767670898437500000000000000
(.stop 191 t17514 t17184)
(.stop 127 t17515 t17184)))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.left false 781250000000000000000000000
(.stop 319 t17493 t17190)
(.stop 319 t17494 t17190))
(.left false 781250000000000000000000000
(.stop 191 t17495 t17190)
(.stop 191 t17496 t17190)))
(.left true 767670898437500000000000000
(.stop 255 t17514 t17192)
(.stop 127 t17515 t17192))))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.left false 843750000000000000000000000
(.stop 255 t17502 t17183)
(.stop 255 t17504 t17183))
(.left false 843750000000000000000000000
(.stop 191 t17503 t17183)
(.stop 191 t17505 t17183)))
(.left true 767670898437500000000000000
(.stop 255 t18118 t17184)
(.stop 159 t18114 t17184)))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.left false 843750000000000000000000000
(.stop 255 t17502 t17190)
(.stop 255 t17504 t17190))
(.left false 843750000000000000000000000
(.stop 191 t17503 t17190)
(.stop 191 t17505 t17190)))
(.left true 767670898437500000000000000
(.stop 255 t18118 t17192)
(.stop 159 t18114 t17192)))))))
(.left true 614609375000000000000000000
(.right false 600250000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 255 t18148 t17183)
(.left false 937500000000000000000000000
(.stop 191 t17517 t17184)
(.stop 159 t17521 t17184)))
(.left false 937500000000000000000000000
(.right true 163750000000000000000000000
(.stop 319 t17518 t17183)
(.right true 193437500000000000000000000
(.stop 191 t17518 t17225)
(.stop 127 t17518 t17226)))
(.right true 163750000000000000000000000
(.stop 191 t17524 t17183)
(.stop 191 t17524 t17184))))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 255 t18148 t17190)
(.left false 937500000000000000000000000
(.stop 159 t17517 t17192)
(.stop 127 t17521 t17192)))
(.left false 937500000000000000000000000
(.right true 163750000000000000000000000
(.stop 255 t17518 t17190)
(.right true 193437500000000000000000000
(.stop 191 t17518 t17780)
(.stop 159 t17518 t17781)))
(.right true 163750000000000000000000000
(.stop 191 t17524 t17190)
(.stop 191 t17524 t17192)))))
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.left false 937500000000000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 319 t17607 t17183)
(.left false 906250000000000000000000000
(.stop 255 t17526 t17183)
(.stop 255 t17541 t17183)))
(.right true 193437500000000000000000000
(.stop 255 t18134 t17225)
(.stop 127 t18134 t17226)))
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 255 t17612 t17183)
(.stop 319 t17644 t17183))
(.right true 193437500000000000000000000
(.stop 255 t18137 t17225)
(.stop 127 t18137 t17226))))
(.left false 937500000000000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 255 t17607 t17190)
(.left false 906250000000000000000000000
(.stop 255 t17526 t17190)
(.stop 255 t17541 t17190)))
(.left true 663256835937500000000000000
(.stop 255 t17607 t17192)
(.stop 255 t18149 t17192)))
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 255 t17612 t17190)
(.stop 255 t17644 t17190))
(.right true 193437500000000000000000000
(.stop 255 t18137 t17780)
(.stop 127 t18137 t17781)))))
(.left false 937500000000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.left false 906250000000000000000000000
(.stop 255 t17532 t17183)
(.stop 255 t17546 t17183))
(.left false 906250000000000000000000000
(.stop 191 t17533 t17183)
(.stop 191 t17538 t17183)))
(.left true 767670898437500000000000000
(.stop 255 t18150 t17184)
(.stop 159 t18151 t17184)))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.left false 906250000000000000000000000
(.stop 255 t17532 t17190)
(.stop 255 t17546 t17190))
(.left false 906250000000000000000000000
(.stop 191 t17533 t17190)
(.stop 191 t17538 t17190)))
(.left true 767670898437500000000000000
(.stop 191 t18150 t17192)
(.stop 159 t18151 t17192))))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.left false 968750000000000000000000000
(.stop 255 t17588 t17183)
(.stop 191 t17595 t17183))
(.left false 968750000000000000000000000
(.stop 191 t17589 t17183)
(.stop 191 t17596 t17183)))
(.left true 767670898437500000000000000
(.stop 191 t18152 t17184)
(.stop 159 t18153 t17184)))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.stop 359 t18152 t17190)
(.stop 319 t18153 t17190))
(.stop 255 t18140 t17192))))))))
(.left false 875000000000000000000000000
(.right false 514500000000000000000000000
(.left true 1070234375000000000000000000
(.left false 812500000000000000000000000
(.right false 428750000000000000000000000
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.stop 127 t17657 t17159)
(.stop 95 t17658 t17159))
(.stop 95 t17650 t17160))
(.stop 95 t17651 t17166))
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.stop 159 t17657 t17167)
(.stop 95 t17658 t17167))
(.stop 95 t17650 t17168))
(.stop 95 t17651 t17162)))
(.right false 428750000000000000000000000
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.stop 191 t17667 t17159)
(.stop 127 t17662 t17159))
(.stop 95 t18141 t17160))
(.stop 127 t17656 t17166))
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.stop 191 t17667 t17167)
(.stop 127 t17662 t17167))
(.stop 127 t18141 t17168))
(.stop 127 t17656 t17162))))
(.left false 812500000000000000000000000
(.stop 95 t17663 t17802)
(.left true 1207871093750000000000000000
(.stop 63 t17668 t17802)
(.stop 47 t17669 t17802))))
(.left true 1070234375000000000000000000
(.left false 812500000000000000000000000
(.left true 942089843750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.stop 159 t17657 t17183)
(.stop 95 t17658 t17183))
(.stop 95 t17650 t17184))
(.left true 881577148437500000000000000
(.right true 163750000000000000000000000
(.stop 159 t17657 t17190)
(.stop 95 t17657 t17192))
(.stop 127 t17658 t17180)))
(.right false 600250000000000000000000000
(.stop 95 t17651 t17179)
(.stop 95 t17651 t17180)))
(.left true 942089843750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.stop 191 t17667 t17183)
(.stop 127 t17662 t17183))
(.stop 127 t18141 t17184))
(.left true 881577148437500000000000000
(.right true 163750000000000000000000000
(.stop 255 t17667 t17190)
(.stop 127 t17667 t17192))
(.stop 191 t17662 t17180)))
(.right false 600250000000000000000000000
(.stop 127 t17656 t17179)
(.stop 127 t17656 t17180))))
(.left false 812500000000000000000000000
(.stop 95 t17663 t17807)
(.left true 1207871093750000000000000000
(.stop 63 t17668 t17807)
(.stop 47 t17669 t17807)))))
(.right false 514500000000000000000000000
(.left true 1070234375000000000000000000
(.left false 937500000000000000000000000
(.right false 428750000000000000000000000
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.left false 906250000000000000000000000
(.stop 159 t17673 t17159)
(.stop 159 t17671 t17159))
(.stop 127 t17690 t17159))
(.stop 127 t18142 t17160))
(.right true 163750000000000000000000000
(.stop 127 t17675 t17159)
(.stop 63 t17675 t17160)))
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.stop 319 t17691 t17167)
(.stop 159 t17690 t17167))
(.stop 127 t18142 t17168))
(.stop 191 t17675 t17162)))
(.right false 428750000000000000000000000
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.left false 968750000000000000000000000
(.left true 881577148437500000000000000
(.stop 159 t17676 t17159)
(.stop 127 t17677 t17159))
(.left true 881577148437500000000000000
(.stop 159 t17678 t17159)
(.stop 127 t17679 t17159)))
(.stop 159 t18145 t17160))
(.right true 163750000000000000000000000
(.stop 127 t17680 t17159)
(.stop 95 t17680 t17160)))
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.left false 968750000000000000000000000
(.stop 159 t17676 t17167)
(.stop 159 t17678 t17167))
(.stop 159 t17693 t17167))
(.stop 159 t18145 t17168))
(.right true 163750000000000000000000000
(.stop 127 t17680 t17167)
(.stop 95 t17680 t17168)))))
(.left false 937500000000000000000000000
(.left true 1207871093750000000000000000
(.stop 95 t17686 t17802)
(.stop 47 t17687 t17802))
(.left true 1207871093750000000000000000
(.right false 428750000000000000000000000
(.stop 63 t17688 t17166)
(.stop 63 t17688 t17162))
(.stop 47 t17689 t17802))))
(.left true 1070234375000000000000000000
(.left false 937500000000000000000000000
(.left true 942089843750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.stop 255 t17691 t17183)
(.stop 159 t17690 t17183))
(.stop 159 t18142 t17184))
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.stop 255 t17691 t17190)
(.stop 159 t17690 t17190))
(.stop 159 t18142 t17192)))
(.right false 600250000000000000000000000
(.stop 159 t17675 t17179)
(.stop 159 t17675 t17180)))
(.left true 942089843750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.stop 255 t17692 t17183)
(.stop 159 t17693 t17183))
(.stop 159 t18145 t17184))
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.stop 255 t17692 t17190)
(.stop 159 t17693 t17190))
(.stop 159 t18145 t17192)))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t17680 t17183)
(.stop 95 t17680 t17184))
(.left true 1004975585937500000000000000
(.stop 159 t17696 t17180)
(.stop 95 t17697 t17180)))))
(.left false 937500000000000000000000000
(.left true 1207871093750000000000000000
(.stop 95 t17686 t17807)
(.stop 47 t17687 t17807))
(.left true 1207871093750000000000000000
(.stop 95 t17688 t17807)
(.stop 47 t17689 t17807))))))))))
(.left false 750000000000000000000000000
(.left true 2873750000000000000000000000
(.left true 2038437500000000000000000000
(.left false 625000000000000000000000000
(.right false 343000000000000000000000000
(.left true 1677734375000000000000000000
(.stop 31 t17700 t17801)
(.stop 23 t17701 t17801))
(.left true 1677734375000000000000000000
(.stop 31 t17700 t17812)
(.stop 23 t17701 t17812)))
(.right false 343000000000000000000000000
(.left true 1677734375000000000000000000
(.stop 47 t17702 t17801)
(.stop 23 t17703 t17801))
(.left true 1677734375000000000000000000
(.stop 47 t17702 t17812)
(.stop 23 t17703 t17812))))
(.left false 625000000000000000000000000
(.stop 23 t17704 t17976)
(.stop 31 t17705 t17976)))
(.left true 3860937500000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t17706 t17976)
(.stop 23 t17707 t17976))
(.left false 625000000000000000000000000
(.stop 15 t17708 t17976)
(.stop 15 t17709 t17976))))
(.left true 2873750000000000000000000000
(.left true 2038437500000000000000000000
(.left false 875000000000000000000000000
(.right false 343000000000000000000000000
(.left true 1677734375000000000000000000
(.stop 47 t17710 t17801)
(.stop 31 t17711 t17801))
(.left true 1677734375000000000000000000
(.right false 514500000000000000000000000
(.stop 47 t17710 t17802)
(.stop 47 t17710 t17807))
(.stop 31 t17711 t17812)))
(.right false 343000000000000000000000000
(.left true 1677734375000000000000000000
(.left false 937500000000000000000000000
(.stop 47 t17714 t17801)
(.stop 47 t17715 t17801))
(.stop 31 t17716 t17801))
(.left true 1677734375000000000000000000
(.right false 514500000000000000000000000
(.left false 937500000000000000000000000
(.stop 47 t17714 t17802)
(.stop 47 t17715 t17802))
(.stop 95 t18154 t17807))
(.stop 47 t17716 t17812))))
(.left false 875000000000000000000000000
(.left true 2437109375000000000000000000
(.stop 23 t17717 t17976)
(.stop 23 t17718 t17976))
(.left true 2437109375000000000000000000
(.stop 31 t17719 t17976)
(.stop 23 t17720 t17976))))
(.left false 875000000000000000000000000
(.left true 3860937500000000000000000000
(.stop 23 t17721 t17976)
(.stop 15 t17722 t17976))
(.left true 3860937500000000000000000000
(.left true 3348359375000000000000000000
(.stop 15 t17723 t17976)
(.stop 15 t17724 t17976))
(.left true 4411484375000000000000000000
(.stop 15 t17725 t17976)
(.stop 11 t17726 t17976))))))))

theorem tree00_ok : Route.test 92 359 61472008613607 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ pairs) : Packed.Proved (valid_wide row.band) (valid_narrow row.band)
    (pairForm row h) 92 359 row.intermediate := by
  intro i j hi hj
  cases i <;> cases j
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y1_ok tree01_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y0_ok tree10_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y1_ok tree11_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R035
